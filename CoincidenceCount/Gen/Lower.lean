module
public import CoincidenceCount.Gen.Left

@[expose] public section
/-!
# CoincidenceCount.Gen.Lower

A LOWER BOUND FOR THE WALK COUNT AT `0`, general, for a monic quartic `quartic c`.
`CoincidenceCount/Gen/Left.lean` gives `aⁿ·v(0) ≤ bⁿ·∑ᵢ v(i)·Wₙ(i)` from a lower left inequality `a·v ≤ b·Aᵀv`
(`Wₙ(i) = fullWalksG c n i`, the weighted `n`-step walks from `i` to `0`).  To turn the weighted sum into
`Wₙ(0)` itself one needs every state `i` of the sum to be reachable from `0`:
  * `fullWalksG_step_le`: `Wₙ(step s d) ≤ Wₙ₊₁(s)` (one more first step);
  * `fullWalksG_zero_mono`: `Wₙ(0) ≤ Wₙ₊ₖ(0)` (the loop at `0`);
  * `reachOKT` (a `Bool`) on a depth tree: every state is `0` or has a predecessor in the tree whose
    depth is one less; `fullWalksG_le_of_reach`: then `Wₙ(i) ≤ Wₙ₊ₖ(0)` for a state `i` of depth `k`;
  * `wsum_le_of_reach`: `∑ᵢ v(i)·Wₙ(i) ≤ (∑ᵢ v(i)) · Wₙ₊K(0)` when all depths are `≤ K`.
  * `wtot_le`: `∑ᵢ v(i) ≤ size · B` when no weight exceeds `B` (`STree.keys_length`).
No limit, no spectral radius: finite inequalities in `ℕ` only.
-/

open Polynomial

namespace CoincidenceCount

theorem stepG_zero_zero (c : St) : stepG c 0 0 = 0 := by
  obtain ⟨c0, c1, c2, c3⟩ := c
  show ((-(c0 * (0 : ℤ)) + 0, (0 : ℤ) - c1 * 0, (0 : ℤ) - c2 * 0, (0 : ℤ) - c3 * 0) : St)
    = ((0, 0, 0, 0) : St)
  simp

theorem fullWalksG_step_le (c : St) (n : ℕ) (s : St) (d : ℤ) (hd : d = 0 ∨ d = 1 ∨ d = -1) :
    fullWalksG c n (stepG c s d) ≤ fullWalksG c (n + 1) s := by
  rw [fullWalksG_succ]
  rcases hd with rfl | rfl | rfl <;> omega

theorem fullWalksG_zero_le_succ (c : St) (n : ℕ) :
    fullWalksG c n 0 ≤ fullWalksG c (n + 1) 0 := by
  have h := fullWalksG_step_le c n 0 0 (Or.inl rfl)
  rwa [stepG_zero_zero] at h

theorem fullWalksG_zero_mono (c : St) (n k : ℕ) :
    fullWalksG c n 0 ≤ fullWalksG c (n + k) 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact le_trans ih (fullWalksG_zero_le_succ c (n + k))

/-- A depth tree: every state is `0`, or one of its three predecessors is in the tree with a depth one
less than its own. -/
def reachOKT (pred : St → ℤ → St) (dt : STree) : Bool :=
  dt.all fun i => decide (i = 0)
    || (dt.has (pred i 0) && decide (dt.wt (pred i 0) + 1 = dt.wt i))
    || (dt.has (pred i 1) && decide (dt.wt (pred i 1) + 1 = dt.wt i))
    || (dt.has (pred i (-1)) && decide (dt.wt (pred i (-1)) + 1 = dt.wt i))

theorem fullWalksG_le_of_reach (c : St) (pred : St → ℤ → St)
    (hpr : ∀ s d, stepG c (pred s d) d = s) (dt : STree) (h : reachOKT pred dt = true) :
    ∀ k i, STree.Mem i dt → dt.wt i = k → ∀ n, fullWalksG c n i ≤ fullWalksG c (n + k) 0 := by
  have hall := STree.all_of_mem _ dt h
  intro k
  induction k with
  | zero =>
    intro i hi hk n
    have hi' := hall i hi
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi'
    rcases hi' with ((hi' | ⟨-, h1⟩) | ⟨-, h1⟩) | ⟨-, h1⟩
    · rw [hi']
      exact le_rfl
    · omega
    · omega
    · omega
  | succ k ih =>
    intro i hi hk n
    have hi' := hall i hi
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi'
    have key : ∀ d, (d = 0 ∨ d = 1 ∨ d = -1) → dt.has (pred i d) = true →
        dt.wt (pred i d) + 1 = dt.wt i → fullWalksG c n i ≤ fullWalksG c (n + (k + 1)) 0 := by
      intro d hd hm hw
      have h1 := ih (pred i d) (STree.mem_of_has dt _ hm) (by omega) (n + 1)
      have h2 := fullWalksG_step_le c n (pred i d) d hd
      rw [hpr] at h2
      have e : n + 1 + k = n + (k + 1) := by omega
      rw [e] at h1
      exact le_trans h2 h1
    rcases hi' with ((hi' | ⟨hm, hw⟩) | ⟨hm, hw⟩) | ⟨hm, hw⟩
    · rw [hi']
      exact fullWalksG_zero_mono c n (k + 1)
    · exact key 0 (Or.inl rfl) hm hw
    · exact key 1 (Or.inr (Or.inl rfl)) hm hw
    · exact key (-1) (Or.inr (Or.inr rfl)) hm hw

/-- The total weight of the states of a tree. -/
def wtot (vt : STree) : ℕ := ∑ i ∈ vt.keys.toFinset, vt.wt i

theorem wsum_le_of_reach (c : St) (pred : St → ℤ → St)
    (hpr : ∀ s d, stepG c (pred s d) d = s) (dt : STree) (hreach : reachOKT pred dt = true)
    (K : ℕ) (hK : (dt.all fun i => decide (dt.wt i ≤ K)) = true)
    (vt : STree) (hsub : (vt.all fun s => dt.has s) = true) (n : ℕ) :
    wsum c vt n ≤ wtot vt * fullWalksG c (n + K) 0 := by
  unfold wsum wtot
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : STree.Mem i vt := (STree.mem_keys vt i).1 (List.mem_toFinset.1 hi)
  have hd : STree.Mem i dt := STree.mem_of_has dt i (STree.all_of_mem _ vt hsub i hi')
  have h1 := fullWalksG_le_of_reach c pred hpr dt hreach (dt.wt i) i hd rfl n
  have hk : dt.wt i ≤ K := by
    have h3 := STree.all_of_mem _ dt hK i hd
    rw [decide_eq_true_eq] at h3
    exact h3
  have h2 : fullWalksG c (n + dt.wt i) 0 ≤ fullWalksG c (n + K) 0 := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
    rw [hj, ← Nat.add_assoc]
    exact fullWalksG_zero_mono c (n + dt.wt i) j
  exact Nat.mul_le_mul_left _ (le_trans h1 h2)

theorem STree.keys_length : ∀ t : STree, t.keys.length = t.size
  | STree.leaf => rfl
  | STree.node l k v r => by
    show (STree.keys l ++ k :: STree.keys r).length = STree.size l + 1 + STree.size r
    rw [List.length_append, List.length_cons, STree.keys_length l, STree.keys_length r]
    omega

/-- If no weight of the tree exceeds `B`, its total weight is at most `size · B`. -/
theorem wtot_le (vt : STree) (B : ℕ) (hB : (vt.all fun s => decide (vt.wt s ≤ B)) = true) :
    wtot vt ≤ vt.size * B := by
  unfold wtot
  have h1 : ∀ i ∈ vt.keys.toFinset, vt.wt i ≤ B := by
    intro i hi
    have hi' : STree.Mem i vt := (STree.mem_keys vt i).1 (List.mem_toFinset.1 hi)
    have h3 := STree.all_of_mem _ vt hB i hi'
    rw [decide_eq_true_eq] at h3
    exact h3
  calc ∑ i ∈ vt.keys.toFinset, vt.wt i ≤ vt.keys.toFinset.card • B :=
        Finset.sum_le_card_nsmul _ _ _ h1
    _ = vt.keys.toFinset.card * B := by rw [smul_eq_mul]
    _ ≤ vt.keys.length * B := Nat.mul_le_mul_right _ (List.toFinset_card_le _)
    _ = vt.size * B := by rw [STree.keys_length]

end CoincidenceCount
