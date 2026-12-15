module
public import CoincidenceCount.Gen.Tree

@[expose] public section
/-!
# CoincidenceCount.Gen.Left

THE LEFT-VECTOR WALK BOUND, general, for a monic quartic `quartic c` whose step maps are invertible.
`CoincidenceCount/Gen/Cert.lean` bounds the walk count with a RIGHT vector (`q·(2u(s₀) + u(s₁) + u(s₋₁)) ≤ p·u(s)`:
a sum over the SUCCESSORS of `s`).  A published certificate may instead ship a LEFT vector `v`
(`Aᵀv ≤ μv`: a sum over the PREDECESSORS of each state).  This file derives the same bound from a left
vector, with no matrix:
  * `sum_step_reindex`: over a finite set `Ls` of states whose steps stay in `Ls` or die,
    `∑ᵢ v(i)·W(step i d) = ∑ⱼ v(pred j d)·W(j)`  (`pred · d` a two-sided inverse of `step · d`, `v = 0` off `Ls`);
  * `fullWalksG_left_step`: `∑ᵢ v(i)·Wₙ₊₁(i) = ∑ⱼ (Aᵀv)(j)·Wₙ(j)`, `(Aᵀv)(j) = 2v(pred j 0) + v(pred j 1) + v(pred j (-1))`;
  * `fullWalksG_left_upper`, `fullWalksG_left_lower`: `θⁿ·v(0) ≤ ∑ᵢ v(i)·Wₙ(i) ≤ μⁿ·v(0)` from `θv ≤ Aᵀv ≤ μv`;
  * the tree form: `STree.keys`, `colSum`, `leftOKT`, `lowerOKT` (Booleans), `wsum`, `certOKT_facts`,
    `left_upperT`, `left_lowerT`, `fullWalksG_le_of_leftT`, and for a row with real tests and one pair
    test `ZnOf_le_of_rowOKPT_left`.
Here `Wₙ(s) = fullWalksG c n s` is the number of weighted `n`-step walks from `s` to `0` on the full graph.
The trap and the archimedean tests of the row's certificate (`certOKT`) are reused as they are; only the
weight inequality is replaced.
-/

open Polynomial

namespace CoincidenceCount

/-! ## Finite sums over a set of states -/

theorem sum_step_reindex (c : St) (D : St → Prop) (Ls : Finset St) (v : St → ℕ)
    (pred : St → ℤ → St) (hD : ∀ n s, D s → fullWalksG c n s = 0)
    (hpl : ∀ s d, pred (stepG c s d) d = s) (hpr : ∀ s d, stepG c (pred s d) d = s)
    (hv0 : ∀ s, s ∉ Ls → v s = 0) (n : ℕ) (d : ℤ)
    (hLs : ∀ s, s ∈ Ls → stepG c s d ∈ Ls ∨ D (stepG c s d)) :
    ∑ i ∈ Ls, v i * fullWalksG c n (stepG c i d) = ∑ j ∈ Ls, v (pred j d) * fullWalksG c n j := by
  have h1 : ∀ i ∈ Ls, v i * fullWalksG c n (stepG c i d)
      = ∑ j ∈ Ls, if j = stepG c i d then v i * fullWalksG c n j else 0 := by
    intro i hi
    rw [Finset.sum_ite_eq']
    by_cases hmem : stepG c i d ∈ Ls
    · rw [ite_eq_left hmem]
    · rw [ite_eq_right hmem]
      rcases hLs i hi with h | h
      · exact absurd h hmem
      · rw [hD n _ h, mul_zero]
  have h2 : ∀ j ∈ Ls, (∑ i ∈ Ls, if j = stepG c i d then v i * fullWalksG c n j else 0)
      = v (pred j d) * fullWalksG c n j := by
    intro j _
    have h3 : ∀ i ∈ Ls, (if j = stepG c i d then v i * fullWalksG c n j else 0)
        = if i = pred j d then v i * fullWalksG c n j else 0 := by
      intro i _
      by_cases h : i = pred j d
      · have h' : j = stepG c i d := by rw [h, hpr]
        rw [ite_eq_left h, ite_eq_left h']
      · have h' : ¬ j = stepG c i d := by
          intro hj
          apply h
          rw [hj, hpl]
        rw [ite_eq_right h, ite_eq_right h']
    rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq']
    by_cases hmem : pred j d ∈ Ls
    · rw [ite_eq_left hmem]
    · rw [ite_eq_right hmem, hv0 _ hmem, zero_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]

theorem fullWalksG_left_zero (c : St) (Ls : Finset St) (v : St → ℕ) (h0 : (0 : St) ∈ Ls) :
    ∑ i ∈ Ls, v i * fullWalksG c 0 i = v 0 := by
  have h1 : ∀ i ∈ Ls, v i * fullWalksG c 0 i = if i = 0 then v i else 0 := by
    intro i _
    rw [fullWalksG_zero]
    by_cases h : i = 0
    · simp [h]
    · simp [h]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', ite_eq_left h0]

theorem fullWalksG_left_step (c : St) (D : St → Prop) (Ls : Finset St) (v : St → ℕ)
    (pred : St → ℤ → St) (hD : ∀ n s, D s → fullWalksG c n s = 0)
    (hLs : ∀ s d, (d = 0 ∨ d = 1 ∨ d = -1) → s ∈ Ls → stepG c s d ∈ Ls ∨ D (stepG c s d))
    (hpl : ∀ s d, pred (stepG c s d) d = s) (hpr : ∀ s d, stepG c (pred s d) d = s)
    (hv0 : ∀ s, s ∉ Ls → v s = 0) (n : ℕ) :
    ∑ i ∈ Ls, v i * fullWalksG c (n + 1) i
      = ∑ j ∈ Ls, (2 * v (pred j 0) + v (pred j 1) + v (pred j (-1))) * fullWalksG c n j := by
  have e0 := sum_step_reindex c D Ls v pred hD hpl hpr hv0 n 0
    (fun s hs => hLs s 0 (Or.inl rfl) hs)
  have e1 := sum_step_reindex c D Ls v pred hD hpl hpr hv0 n 1
    (fun s hs => hLs s 1 (Or.inr (Or.inl rfl)) hs)
  have e2 := sum_step_reindex c D Ls v pred hD hpl hpr hv0 n (-1)
    (fun s hs => hLs s (-1) (Or.inr (Or.inr rfl)) hs)
  have hexp : ∀ i ∈ Ls, v i * fullWalksG c (n + 1) i
      = 2 * (v i * fullWalksG c n (stepG c i 0)) + v i * fullWalksG c n (stepG c i 1)
        + v i * fullWalksG c n (stepG c i (-1)) := by
    intro i _
    rw [fullWalksG_succ]
    ring
  have hcol : ∀ j ∈ Ls, (2 * v (pred j 0) + v (pred j 1) + v (pred j (-1))) * fullWalksG c n j
      = 2 * (v (pred j 0) * fullWalksG c n j) + v (pred j 1) * fullWalksG c n j
        + v (pred j (-1)) * fullWalksG c n j := by
    intro j _
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_congr rfl hcol, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, e0, e1, e2]

theorem fullWalksG_left_upper (c : St) (D : St → Prop) (Ls : Finset St) (v : St → ℕ)
    (pred : St → ℤ → St) (p q : ℕ) (hD : ∀ n s, D s → fullWalksG c n s = 0)
    (hLs : ∀ s d, (d = 0 ∨ d = 1 ∨ d = -1) → s ∈ Ls → stepG c s d ∈ Ls ∨ D (stepG c s d))
    (hpl : ∀ s d, pred (stepG c s d) d = s) (hpr : ∀ s d, stepG c (pred s d) d = s)
    (hv0 : ∀ s, s ∉ Ls → v s = 0)
    (hLv : ∀ j ∈ Ls, q * (2 * v (pred j 0) + v (pred j 1) + v (pred j (-1))) ≤ p * v j)
    (h0 : (0 : St) ∈ Ls) (n : ℕ) :
    q ^ n * ∑ i ∈ Ls, v i * fullWalksG c n i ≤ p ^ n * v 0 := by
  induction n with
  | zero =>
    rw [fullWalksG_left_zero c Ls v h0]
    simp
  | succ n ih =>
    have hle : q * ∑ j ∈ Ls, (2 * v (pred j 0) + v (pred j 1) + v (pred j (-1)))
          * fullWalksG c n j ≤ p * ∑ j ∈ Ls, v j * fullWalksG c n j := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      calc q * ((2 * v (pred j 0) + v (pred j 1) + v (pred j (-1))) * fullWalksG c n j)
          = (q * (2 * v (pred j 0) + v (pred j 1) + v (pred j (-1)))) * fullWalksG c n j := by
            ring
        _ ≤ (p * v j) * fullWalksG c n j := Nat.mul_le_mul_right _ (hLv j hj)
        _ = p * (v j * fullWalksG c n j) := by ring
    rw [fullWalksG_left_step c D Ls v pred hD hLs hpl hpr hv0 n]
    calc q ^ (n + 1) * ∑ j ∈ Ls, (2 * v (pred j 0) + v (pred j 1) + v (pred j (-1)))
            * fullWalksG c n j
        = q ^ n * (q * ∑ j ∈ Ls, (2 * v (pred j 0) + v (pred j 1) + v (pred j (-1)))
            * fullWalksG c n j) := by ring
      _ ≤ q ^ n * (p * ∑ j ∈ Ls, v j * fullWalksG c n j) := Nat.mul_le_mul_left _ hle
      _ = p * (q ^ n * ∑ j ∈ Ls, v j * fullWalksG c n j) := by ring
      _ ≤ p * (p ^ n * v 0) := Nat.mul_le_mul_left _ ih
      _ = p ^ (n + 1) * v 0 := by ring

theorem fullWalksG_left_lower (c : St) (D : St → Prop) (Ls : Finset St) (v : St → ℕ)
    (pred : St → ℤ → St) (a b : ℕ) (hD : ∀ n s, D s → fullWalksG c n s = 0)
    (hLs : ∀ s d, (d = 0 ∨ d = 1 ∨ d = -1) → s ∈ Ls → stepG c s d ∈ Ls ∨ D (stepG c s d))
    (hpl : ∀ s d, pred (stepG c s d) d = s) (hpr : ∀ s d, stepG c (pred s d) d = s)
    (hv0 : ∀ s, s ∉ Ls → v s = 0)
    (hLv : ∀ j ∈ Ls, a * v j ≤ b * (2 * v (pred j 0) + v (pred j 1) + v (pred j (-1))))
    (h0 : (0 : St) ∈ Ls) (n : ℕ) :
    a ^ n * v 0 ≤ b ^ n * ∑ i ∈ Ls, v i * fullWalksG c n i := by
  induction n with
  | zero =>
    rw [fullWalksG_left_zero c Ls v h0]
    simp
  | succ n ih =>
    have hle : a * ∑ j ∈ Ls, v j * fullWalksG c n j
        ≤ b * ∑ j ∈ Ls, (2 * v (pred j 0) + v (pred j 1) + v (pred j (-1)))
          * fullWalksG c n j := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      calc a * (v j * fullWalksG c n j) = (a * v j) * fullWalksG c n j := by ring
        _ ≤ (b * (2 * v (pred j 0) + v (pred j 1) + v (pred j (-1)))) * fullWalksG c n j :=
            Nat.mul_le_mul_right _ (hLv j hj)
        _ = b * ((2 * v (pred j 0) + v (pred j 1) + v (pred j (-1))) * fullWalksG c n j) := by
            ring
    rw [fullWalksG_left_step c D Ls v pred hD hLs hpl hpr hv0 n]
    calc a ^ (n + 1) * v 0 = a * (a ^ n * v 0) := by ring
      _ ≤ a * (b ^ n * ∑ j ∈ Ls, v j * fullWalksG c n j) := Nat.mul_le_mul_left _ ih
      _ = b ^ n * (a * ∑ j ∈ Ls, v j * fullWalksG c n j) := by ring
      _ ≤ b ^ n * (b * ∑ j ∈ Ls, (2 * v (pred j 0) + v (pred j 1) + v (pred j (-1)))
            * fullWalksG c n j) := Nat.mul_le_mul_left _ hle
      _ = b ^ (n + 1) * ∑ j ∈ Ls, (2 * v (pred j 0) + v (pred j 1) + v (pred j (-1)))
            * fullWalksG c n j := by ring

/-! ## The tree form -/

namespace STree

/-- The keys of a tree. -/
def keys : STree → List St
  | leaf => []
  | node l k _ r => keys l ++ k :: keys r

theorem mem_keys : ∀ (t : STree) (s : St), s ∈ t.keys ↔ Mem s t
  | leaf, s => by
    show s ∈ ([] : List St) ↔ False
    simp
  | node l k v r, s => by
    have hl := mem_keys l s
    have hr := mem_keys r s
    show s ∈ keys l ++ k :: keys r ↔ (Mem s l ∨ k = s ∨ Mem s r)
    rw [List.mem_append, List.mem_cons, hl, hr]
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h)

theorem wt_eq_zero_of_not_mem (t : STree) (s : St) (h : ¬ Mem s t) : t.wt s = 0 := by
  unfold wt
  cases hf : t.find s with
  | none => rfl
  | some v => exact absurd (mem_of_find t s v hf) h

end STree

/-- `(Aᵀv)(j)`: the weights of the three predecessors of `j`, with the edge weights 2, 1, 1. -/
def colSum (pred : St → ℤ → St) (vt : STree) (j : St) : ℕ :=
  2 * vt.wt (pred j 0) + vt.wt (pred j 1) + vt.wt (pred j (-1))

/-- The upper left inequality `q·(Aᵀv)(j) ≤ p·v(j)` at every state of the tree. -/
def leftOKT (pred : St → ℤ → St) (vt : STree) (p q : ℕ) : Bool :=
  vt.all fun j => decide (q * colSum pred vt j ≤ p * vt.wt j)

/-- The lower left inequality `a·v(j) ≤ b·(Aᵀv)(j)` at every state of the tree. -/
def lowerOKT (pred : St → ℤ → St) (vt : STree) (a b : ℕ) : Bool :=
  vt.all fun j => decide (a * vt.wt j ≤ b * colSum pred vt j)

/-- The weighted number of `n`-step walks into `0` from the states of the tree. -/
def wsum (c : St) (vt : STree) (n : ℕ) : ℕ :=
  ∑ i ∈ vt.keys.toFinset, vt.wt i * fullWalksG c n i

/-- What `certOKT` establishes besides its bound: the dead states (trap or killed) have no walk to `0`,
and every step from a live state is live or dead. -/
theorem certOKT_facts (c : St) (E : St → Prop) (hE0 : ¬ E 0)
    (hEs : ∀ s d, (d = 0 ∨ d = 1 ∨ d = -1) → E s → E (stepG c s d))
    (chk : St → Bool) (hchk : ∀ s, chk s = true → E s)
    (trap live : STree) (p q : ℕ) (hcert : certOKT c chk trap live p q = true) :
    (∀ n s, (STree.Mem s trap ∨ E s) → fullWalksG c n s = 0)
      ∧ (∀ s d, (d = 0 ∨ d = 1 ∨ d = -1) → STree.Mem s live →
          (STree.Mem (stepG c s d) live ∨ (STree.Mem (stepG c s d) trap ∨ E (stepG c s d)))) := by
  simp only [certOKT, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨h0, htrap⟩, hlive⟩, _hz⟩, _hu⟩ := hcert
  have h0' := STree.all_of_mem _ trap h0
  have htrap' := STree.all_of_mem _ trap htrap
  have hlive' := STree.all_of_mem _ live hlive
  have hok : ∀ s, okDeadT chk trap s = true → (STree.Mem s trap ∨ E s) := by
    intro s h
    simp only [okDeadT, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inl (STree.mem_of_has trap s h)
    · exact Or.inr (hchk s h)
  have hDs : ∀ s d, (d = 0 ∨ d = 1 ∨ d = -1) → (STree.Mem s trap ∨ E s) →
      (STree.Mem (stepG c s d) trap ∨ E (stepG c s d)) := by
    intro s d hd hs
    rcases hs with hs | hs
    · have h := htrap' s hs
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨a0, a1⟩, a2⟩ := h
      rcases hd with rfl | rfl | rfl
      · exact hok _ a0
      · exact hok _ a1
      · exact hok _ a2
    · exact Or.inr (hEs s d hd hs)
  have hD0 : ¬ (STree.Mem (0 : St) trap ∨ E 0) := by
    rintro (h | h)
    · have h1 := h0' 0 h
      simp at h1
    · exact hE0 h
  have hD := fullWalksG_eq_zero_of_closed c (fun s => STree.Mem s trap ∨ E s) hD0 hDs
  have hokL : ∀ s, okLiveT chk trap live s = true →
      (STree.Mem s live ∨ (STree.Mem s trap ∨ E s)) := by
    intro s h
    simp only [okLiveT, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inl (STree.mem_of_has live s h)
    · exact Or.inr (hok s h)
  have hLs : ∀ s d, (d = 0 ∨ d = 1 ∨ d = -1) → STree.Mem s live →
      (STree.Mem (stepG c s d) live ∨ (STree.Mem (stepG c s d) trap ∨ E (stepG c s d))) := by
    intro s d hd hs
    have h := hlive' s hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨l0, l1⟩, l2⟩, -⟩ := h
    rcases hd with rfl | rfl | rfl
    · exact hokL _ l0
    · exact hokL _ l1
    · exact hokL _ l2
  exact ⟨hD, hLs⟩

/-- The hypotheses of the left-vector lemmas, for a weight tree `vt` on the same states as `live`. -/
theorem left_setupT (c : St) (E : St → Prop) (hE0 : ¬ E 0)
    (hEs : ∀ s d, (d = 0 ∨ d = 1 ∨ d = -1) → E s → E (stepG c s d))
    (chk : St → Bool) (hchk : ∀ s, chk s = true → E s)
    (trap live : STree) (p0 q0 : ℕ) (hcert : certOKT c chk trap live p0 q0 = true)
    (vt : STree) (hsub : (vt.all fun s => live.has s) = true)
    (hsup : (live.all fun s => vt.has s) = true) (h0 : vt.has 0 = true) :
    (∀ n s, (STree.Mem s trap ∨ E s) → fullWalksG c n s = 0)
      ∧ (∀ s d, (d = 0 ∨ d = 1 ∨ d = -1) → s ∈ vt.keys.toFinset →
          stepG c s d ∈ vt.keys.toFinset ∨ (STree.Mem (stepG c s d) trap ∨ E (stepG c s d)))
      ∧ (∀ s, s ∉ vt.keys.toFinset → vt.wt s = 0) ∧ (0 : St) ∈ vt.keys.toFinset := by
  obtain ⟨hD, hLs⟩ := certOKT_facts c E hE0 hEs chk hchk trap live p0 q0 hcert
  have hmem : ∀ s, s ∈ vt.keys.toFinset ↔ STree.Mem s vt := by
    intro s
    rw [List.mem_toFinset, STree.mem_keys]
  refine ⟨hD, ?_, ?_, ?_⟩
  · intro s d hd hs
    have hsl : STree.Mem s live :=
      STree.mem_of_has live s (STree.all_of_mem _ vt hsub s ((hmem s).1 hs))
    rcases hLs s d hd hsl with h | h
    · exact Or.inl ((hmem _).2
        (STree.mem_of_has vt _ (STree.all_of_mem _ live hsup _ h)))
    · exact Or.inr h
  · intro s hs
    exact STree.wt_eq_zero_of_not_mem vt s (fun h => hs ((hmem s).2 h))
  · exact (hmem 0).2 (STree.mem_of_has vt 0 h0)

section
variable (c : St) (E : St → Prop) (hE0 : ¬ E 0)
  (hEs : ∀ s d, (d = 0 ∨ d = 1 ∨ d = -1) → E s → E (stepG c s d))
  (chk : St → Bool) (hchk : ∀ s, chk s = true → E s)
  (trap live : STree) (p0 q0 : ℕ) (hcert : certOKT c chk trap live p0 q0 = true)
  (pred : St → ℤ → St) (hpl : ∀ s d, pred (stepG c s d) d = s)
  (hpr : ∀ s d, stepG c (pred s d) d = s)
  (vt : STree) (hsub : (vt.all fun s => live.has s) = true)
  (hsup : (live.all fun s => vt.has s) = true) (h0 : vt.has 0 = true)
include hE0 hEs hchk hcert hpl hpr hsub hsup h0

/-- Upper side: from `q·Aᵀv ≤ p·v`, `qⁿ · ∑ᵢ v(i)·Wₙ(i) ≤ pⁿ · v(0)`. -/
theorem left_upperT (p q : ℕ) (hleft : leftOKT pred vt p q = true) (n : ℕ) :
    q ^ n * wsum c vt n ≤ p ^ n * vt.wt 0 := by
  obtain ⟨hD, hLs, hv0, hz⟩ := left_setupT c E hE0 hEs chk hchk trap live p0 q0 hcert vt hsub hsup h0
  have hLv : ∀ j ∈ vt.keys.toFinset,
      q * (2 * vt.wt (pred j 0) + vt.wt (pred j 1) + vt.wt (pred j (-1))) ≤ p * vt.wt j := by
    intro j hj
    have hj' : STree.Mem j vt := (STree.mem_keys vt j).1 (List.mem_toFinset.1 hj)
    have h := STree.all_of_mem _ vt hleft j hj'
    rw [decide_eq_true_eq] at h
    exact h
  exact fullWalksG_left_upper c (fun s => STree.Mem s trap ∨ E s) vt.keys.toFinset vt.wt pred p q
    hD hLs hpl hpr hv0 hLv hz n

/-- Lower side: from `a·v ≤ b·Aᵀv`, `aⁿ · v(0) ≤ bⁿ · ∑ᵢ v(i)·Wₙ(i)`. -/
theorem left_lowerT (a b : ℕ) (hlow : lowerOKT pred vt a b = true) (n : ℕ) :
    a ^ n * vt.wt 0 ≤ b ^ n * wsum c vt n := by
  obtain ⟨hD, hLs, hv0, hz⟩ := left_setupT c E hE0 hEs chk hchk trap live p0 q0 hcert vt hsub hsup h0
  have hLv : ∀ j ∈ vt.keys.toFinset,
      a * vt.wt j ≤ b * (2 * vt.wt (pred j 0) + vt.wt (pred j 1) + vt.wt (pred j (-1))) := by
    intro j hj
    have hj' : STree.Mem j vt := (STree.mem_keys vt j).1 (List.mem_toFinset.1 hj)
    have h := STree.all_of_mem _ vt hlow j hj'
    rw [decide_eq_true_eq] at h
    exact h
  exact fullWalksG_left_lower c (fun s => STree.Mem s trap ∨ E s) vt.keys.toFinset vt.wt pred a b
    hD hLs hpl hpr hv0 hLv hz n

/-- The walk count at `0` from a left vector: `qⁿ · Wₙ(0) ≤ pⁿ`. -/
theorem fullWalksG_le_of_leftT (hpos : 0 < vt.wt 0) (p q : ℕ)
    (hleft : leftOKT pred vt p q = true) (n : ℕ) : q ^ n * fullWalksG c n 0 ≤ p ^ n := by
  have hb := left_upperT c E hE0 hEs chk hchk trap live p0 q0 hcert pred hpl hpr vt hsub hsup h0
    p q hleft n
  have hz : (0 : St) ∈ vt.keys.toFinset := by
    rw [List.mem_toFinset, STree.mem_keys]
    exact STree.mem_of_has vt 0 h0
  have hle : vt.wt 0 * fullWalksG c n 0 ≤ wsum c vt n :=
    Finset.single_le_sum (f := fun i => vt.wt i * fullWalksG c n i)
      (fun i _ => Nat.zero_le _) hz
  have hb' : (q ^ n * fullWalksG c n 0) * vt.wt 0 ≤ p ^ n * vt.wt 0 := by
    calc (q ^ n * fullWalksG c n 0) * vt.wt 0 = q ^ n * (vt.wt 0 * fullWalksG c n 0) := by ring
      _ ≤ q ^ n * wsum c vt n := Nat.mul_le_mul_left _ hle
      _ ≤ p ^ n * vt.wt 0 := hb
  exact Nat.le_of_mul_le_mul_right hb' hpos

end

/-! ## A row with real tests and one pair test, bounded by a LEFT vector -/

/-- `qⁿ · Zₙ ≤ pⁿ` from a left vector `vt` on the live states of a row whose certificate `rowOKPT` holds
(with any constants `p0/q0` of its own): the trap and the tests are the row's, the weights are `vt`'s. -/
theorem ZnOf_le_of_rowOKPT_left (c : St) (tests : List RealTest) (P : PairTest) (trap live : STree)
    (p0 q0 : ℕ) (hP : ∃ t m : ℝ, P.Encl c t m) (h : rowOKPT c tests P trap live p0 q0 = true)
    (pred : St → ℤ → St) (hpl : ∀ s d, pred (stepG c s d) d = s)
    (hpr : ∀ s d, stepG c (pred s d) d = s)
    (vt : STree) (hsub : (vt.all fun s => live.has s) = true)
    (hsup : (live.all fun s => vt.has s) = true) (h0 : vt.has 0 = true) (hpos : 0 < vt.wt 0)
    (p q : ℕ) (hleft : leftOKT pred vt p q = true) (n : ℕ) :
    q ^ n * ZnOf (quartic c) n ≤ p ^ n := by
  simp only [rowOKPT, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨htests, hcert⟩, -⟩, -⟩, -⟩ := h
  rw [ZnOf_quartic_eq_fullWalksG]
  exact fullWalksG_le_of_leftT c (fun s => EReal c s ∨ EPair c P s)
    (fun hz => hz.elim (EReal_zero c) (EPair_zero c P))
    (fun s d hd hs => hs.elim (fun h1 => Or.inl (EReal_step c s d hd h1))
      (fun h1 => Or.inr (EPair_step c P s d hd h1)))
    (chkRP tests P) (chkRP_sound c tests P htests hP) trap live p0 q0 hcert pred hpl hpr vt
    hsub hsup h0 hpos p q hleft n

/-- The two-sided statement for the same row: `aⁿ·v(0) ≤ bⁿ·∑ᵢ v(i)·Wₙ(i)` and
`qⁿ·∑ᵢ v(i)·Wₙ(i) ≤ pⁿ·v(0)`, from `a·v ≤ b·Aᵀv` and `q·Aᵀv ≤ p·v`. -/
theorem wsum_sandwich_of_rowOKPT (c : St) (tests : List RealTest) (P : PairTest) (trap live : STree)
    (p0 q0 : ℕ) (hP : ∃ t m : ℝ, P.Encl c t m) (h : rowOKPT c tests P trap live p0 q0 = true)
    (pred : St → ℤ → St) (hpl : ∀ s d, pred (stepG c s d) d = s)
    (hpr : ∀ s d, stepG c (pred s d) d = s)
    (vt : STree) (hsub : (vt.all fun s => live.has s) = true)
    (hsup : (live.all fun s => vt.has s) = true) (h0 : vt.has 0 = true)
    (a b p q : ℕ) (hlow : lowerOKT pred vt a b = true) (hleft : leftOKT pred vt p q = true)
    (n : ℕ) :
    a ^ n * vt.wt 0 ≤ b ^ n * wsum c vt n ∧ q ^ n * wsum c vt n ≤ p ^ n * vt.wt 0 := by
  simp only [rowOKPT, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨htests, hcert⟩, -⟩, -⟩, -⟩ := h
  exact ⟨left_lowerT c (fun s => EReal c s ∨ EPair c P s)
      (fun hz => hz.elim (EReal_zero c) (EPair_zero c P))
      (fun s d hd hs => hs.elim (fun h1 => Or.inl (EReal_step c s d hd h1))
        (fun h1 => Or.inr (EPair_step c P s d hd h1)))
      (chkRP tests P) (chkRP_sound c tests P htests hP) trap live p0 q0 hcert pred hpl hpr vt
      hsub hsup h0 a b hlow n,
    left_upperT c (fun s => EReal c s ∨ EPair c P s)
      (fun hz => hz.elim (EReal_zero c) (EPair_zero c P))
      (fun s d hd hs => hs.elim (fun h1 => Or.inl (EReal_step c s d hd h1))
        (fun h1 => Or.inr (EPair_step c P s d hd h1)))
      (chkRP tests P) (chkRP_sound c tests P htests hP) trap live p0 q0 hcert pred hpl hpr vt
      hsub hsup h0 p q hleft n⟩

end CoincidenceCount
