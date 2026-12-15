module
public import CoincidenceCount.Dead

@[expose] public section
/-!
# CoincidenceCount.Assembly

ASSEMBLY.  The weighted walk count from a state of the nine to `0` in the FULL graph equals the
corresponding entry of `A9ⁿ`: every successor of one of the nine is one of the nine (and then the
edge is the one `A9` records, by `A9_is_induced`) or never returns (`boundary_never_returns`), so
walks from `0` to `0` never leave the nine states.  With `Zn_eq_fullWalks` (CoincidenceCount/Count.lean), `Zₙ(f) = (A9ⁿ)₀₀`.
-/

namespace CoincidenceCount

/-- Summing a walk count over the nine states against the indicator of a state `s'` that is one of
the nine or never returns gives the walk count from `s'`. -/
theorem pick (n w : ℕ) (s' : St)
    (h : (∃ j : Fin 9, s' = st9 j) ∨ ∀ k : ℕ, fullWalks k s' = 0) :
    ∑ j : Fin 9, (if s' = st9 j then w else 0) * fullWalks n (st9 j) = w * fullWalks n s' := by
  by_cases hex : ∃ j : Fin 9, s' = st9 j
  · obtain ⟨j0, rfl⟩ := hex
    have hterm : ∀ j : Fin 9, (if st9 j0 = st9 j then w else 0) * fullWalks n (st9 j)
        = if j = j0 then w * fullWalks n (st9 j0) else 0 := by
      intro j
      by_cases hj : j = j0
      · subst hj
        simp
      · have hne : st9 j0 ≠ st9 j := fun h => hj (st9_injective h).symm
        simp [hne, hj]
    simp only [hterm]
    simp
  · have h0 : fullWalks n s' = 0 := (h.resolve_left hex) n
    have hne : ∀ j : Fin 9, ¬ s' = st9 j := fun j hj => hex ⟨j, hj⟩
    simp [hne, h0]

theorem st9_zero : st9 0 = 0 := by decide

/-- Part (c), all nine states: the full-graph walk count from the state `st9 i` to `0` is
`(A9ⁿ)ᵢ₀`. -/
theorem fullWalks_nine (n : ℕ) : ∀ i : Fin 9, fullWalks n (st9 i) = (A9 ^ n) i 0 := by
  induction n with
  | zero =>
    intro i
    rw [fullWalks_zero, pow_zero, Matrix.one_apply]
    by_cases hi : i = 0
    · subst hi
      simp [st9_zero]
    · have hne : st9 i ≠ 0 := fun h => hi (st9_injective (h.trans st9_zero.symm))
      simp [hne, hi]
  | succ n ih =>
    intro i
    have p0 := pick n 2 (step (st9 i) 0) (boundary_never_returns i 0 (Or.inl rfl))
    have p1 := pick n 1 (step (st9 i) 1) (boundary_never_returns i 1 (Or.inr (Or.inl rfl)))
    have p2 := pick n 1 (step (st9 i) (-1)) (boundary_never_returns i (-1) (Or.inr (Or.inr rfl)))
    calc fullWalks (n + 1) (st9 i)
        = 2 * fullWalks n (step (st9 i) 0) + 1 * fullWalks n (step (st9 i) 1)
            + 1 * fullWalks n (step (st9 i) (-1)) := by
          rw [fullWalks_succ, one_mul, one_mul]
      _ = ∑ j : Fin 9, inducedWeight (st9 i) (st9 j) * fullWalks n (st9 j) := by
          rw [← p0, ← p1, ← p2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [inducedWeight]
          ring
      _ = ∑ j : Fin 9, A9 i j * (A9 ^ n) j 0 :=
          Finset.sum_congr rfl fun j _ => by rw [A9_is_induced i j, ih j]
      _ = (A9 ^ (n + 1)) i 0 := by rw [pow_succ', Matrix.mul_apply]

/-- Part (c): walks from `0` to `0` in the full graph are counted by `(A9ⁿ)₀₀`. -/
theorem fullWalks_zero_eq (n : ℕ) : fullWalks n 0 = (A9 ^ n) 0 0 := by
  have h := fullWalks_nine n 0
  rwa [st9_zero] at h

/-- Parts (a) and (c) together: `Zₙ(f) = (A9ⁿ)₀₀` for every `n`. -/
theorem Zn_eq_walk9 (n : ℕ) : Zn n = (A9 ^ n) 0 0 := by
  rw [Zn_eq_fullWalks, fullWalks_zero_eq]

/-! ### Controls -/

/-- Control, independent of the nine states and of the trap: the full-graph recursion itself,
evaluated by the kernel (3ⁿ branches), gives 2, 4, 8, 16, 34, 72. -/
theorem fullWalks_spot : fullWalks 1 0 = 2 ∧ fullWalks 2 0 = 4 ∧ fullWalks 3 0 = 8 ∧
    fullWalks 4 0 = 16 ∧ fullWalks 5 0 = 34 ∧ fullWalks 6 0 = 72 := by decide +kernel

/-- Control: `Z₅(f) = 34` and `Z₆(f) = 72` from `Zn_eq_fullWalks` and the kernel evaluation of the full-graph
recursion alone (no use of the nine states, of the trap, or of any inequality). -/
theorem Zn_five_six : Zn 5 = 34 ∧ Zn 6 = 72 := by
  rw [Zn_eq_fullWalks, Zn_eq_fullWalks]
  exact ⟨fullWalks_spot.2.2.2.2.1, fullWalks_spot.2.2.2.2.2⟩

/-- Consequence: for every positive root `β` of
`f` in a linearly ordered field and every `n ≥ 1`, `Zₙ(f) < (4/β)ⁿ`. -/
theorem Zn_lt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 4 - β ^ 3 + β ^ 2 - β - 1 = 0) (n : ℕ) (hn : 1 ≤ n) :
    ((Zn n : ℕ) : K) < (4 / β) ^ n := by
  rw [Zn_eq_walk9]
  exact walk9_lt β hβ hroot n hn

end CoincidenceCount
