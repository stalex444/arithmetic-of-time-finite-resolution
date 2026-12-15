module
public import CoincidenceCount.ZnDef

@[expose] public section
/-!
# CoincidenceCount.ZnSmall

A CHECK THAT THE DEFINITION IS THE RIGHT ONE.  Values of `Zn` obtained from the definition of `Zn`
alone: this file imports only `CoincidenceCount/ZnDef.lean` (and Mathlib); it does not use the state graph,
`step`, `A9`, the trap, or any inequality.
  * `Zn 1 = 2`, `Zn 2 = 4`, `Zn 3 = 8`, `Zn 4 = 16`.  These four hold for EVERY monic quartic `f`
    (a polynomial of degree `< 4` divisible by `f` is `0`), so they do not test `f` itself.
  * `Zn 5 = 34`.  This one depends on the coefficients of `f`: the divisibility is reduced, by the
    same degree argument, to a decidable condition on the pair of words, and the 1024 pairs are
    then counted by the kernel (`decide +kernel`).
How the "kernel computation" is meant: divisibility in `ℤ[X]` is not decidable as stated, so each
value needs the degree argument first (a proved lemma); only the final count for `n = 5` is a
kernel evaluation.
-/

open Polynomial

namespace CoincidenceCount

theorem coeff_digits (n : ℕ) (a : Fin n → ℤ) (j : Fin n) :
    (∑ k : Fin n, C (a k) * X ^ (k : ℕ)).coeff (j : ℕ) = a j := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    have hne : (j : ℕ) ≠ (k : ℕ) := fun h => hk (Fin.ext h.symm)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem fPoly_monic_d : fPoly.Monic := by
  unfold fPoly
  monicity!

theorem fPoly_natDegree_d : fPoly.natDegree = 4 := by
  unfold fPoly
  compute_degree!

/-- The degree argument: for `n ≤ 4`, `f` divides `Σₖ aₖ Xᵏ` (`k < n`) only if every `aₖ` is `0`. -/
theorem dvd_digits_iff (n : ℕ) (hn : n ≤ 4) (a : Fin n → ℤ) :
    fPoly ∣ ∑ k : Fin n, C (a k) * X ^ (k : ℕ) ↔ ∀ j : Fin n, a j = 0 := by
  constructor
  · intro h j
    have hzero : ∑ k : Fin n, C (a k) * X ^ (k : ℕ) = 0 := by
      by_contra hne
      have hdeg : (∑ k : Fin n, C (a k) * X ^ (k : ℕ)).degree < (n : WithBot ℕ) :=
        degree_sum_fin_lt a
      have hnat : (∑ k : Fin n, C (a k) * X ^ (k : ℕ)).natDegree < n :=
        (natDegree_lt_iff_degree_lt hne).2 hdeg
      have hlt : (∑ k : Fin n, C (a k) * X ^ (k : ℕ)).natDegree < fPoly.natDegree := by
        rw [fPoly_natDegree_d]
        omega
      exact fPoly_monic_d.not_dvd_of_natDegree_lt hne hlt h
    have hj := coeff_digits n a j
    rw [hzero, coeff_zero] at hj
    exact hj.symm
  · intro h
    have hzero : ∑ k : Fin n, C (a k) * X ^ (k : ℕ) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [h k, map_zero, zero_mul]
    rw [hzero]
    exact dvd_zero _

/-! ### `n ≤ 4` -/

/-- For words of length `n ≤ 4`, the difference polynomial is divisible by `f` exactly when the two
words are equal. -/
theorem dvd_iff_eq_of_le_four (n : ℕ) (hn : n ≤ 4) (w : (Fin n → Fin 2) × (Fin n → Fin 2)) :
    fPoly ∣ ∑ k : Fin n, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ) ↔ w.1 = w.2 := by
  rw [dvd_digits_iff n hn (fun k => ((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ))]
  constructor
  · intro h
    funext j
    have hj := h j
    apply Fin.ext
    omega
  · intro h j
    rw [h]
    exact sub_self _

/-- From the definition alone: `Zₙ(f) = 2ⁿ` for `n ≤ 4`. -/
theorem Zn_of_le_four (n : ℕ) (hn : n ≤ 4) : Zn n = 2 ^ n := by
  unfold Zn
  have e : {w : (Fin n → Fin 2) × (Fin n → Fin 2) //
      fPoly ∣ ∑ k : Fin n, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)}
      ≃ (Fin n → Fin 2) :=
    { toFun := fun w => w.1.1
      invFun := fun u => ⟨(u, u), (dvd_iff_eq_of_le_four n hn (u, u)).2 rfl⟩
      left_inv := by
        rintro ⟨⟨u, v⟩, h⟩
        have huv : u = v := (dvd_iff_eq_of_le_four n hn (u, v)).1 h
        subst huv
        rfl
      right_inv := fun u => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp

theorem Zn_one : Zn 1 = 2 := Zn_of_le_four 1 (by norm_num)
theorem Zn_two : Zn 2 = 4 := Zn_of_le_four 2 (by norm_num)
theorem Zn_three : Zn 3 = 8 := Zn_of_le_four 3 (by norm_num)
theorem Zn_four : Zn 4 = 16 := Zn_of_le_four 4 (by norm_num)

/-! ### `n = 5`: the first value that depends on `f` -/

/-- Division of a degree-`≤ 4` digit polynomial by `f`: quotient `d₄`, remainder of degree `< 4`. -/
theorem five_decomp (d : Fin 5 → ℤ) :
    ∑ k : Fin 5, C (d k) * X ^ (k : ℕ)
      = C (d 4) * fPoly + ∑ k : Fin 4,
          C ((![d 0 + d 4, d 1 + d 4, d 2 - d 4, d 3 + d 4] : Fin 4 → ℤ) k) * X ^ (k : ℕ) := by
  rw [Fin.sum_univ_five, Fin.sum_univ_four]
  unfold fPoly
  simp
  ring

/-- The digit difference `iₖ − jₖ` of a pair of words of length 5. -/
def dg (w : (Fin 5 → Fin 2) × (Fin 5 → Fin 2)) (k : Fin 5) : ℤ :=
  ((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)

/-- The remainder of the difference polynomial modulo `f`, as four integers. -/
def rho5 (w : (Fin 5 → Fin 2) × (Fin 5 → Fin 2)) : Fin 4 → ℤ :=
  ![dg w 0 + dg w 4, dg w 1 + dg w 4, dg w 2 - dg w 4, dg w 3 + dg w 4]

theorem dvd_five_iff (w : (Fin 5 → Fin 2) × (Fin 5 → Fin 2)) :
    fPoly ∣ ∑ k : Fin 5, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)
      ↔ ∀ j : Fin 4, rho5 w j = 0 := by
  have h := five_decomp (dg w)
  have h' : ∑ k : Fin 5, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)
      = C (dg w 4) * fPoly + ∑ k : Fin 4, C (rho5 w k) * X ^ (k : ℕ) := h
  rw [h', dvd_add_right (dvd_mul_left fPoly (C (dg w 4)))]
  exact dvd_digits_iff 4 le_rfl (rho5 w)

/-- The count of the 1024 pairs of words of length 5, by the kernel. -/
theorem count_five :
    Fintype.card {w : (Fin 5 → Fin 2) × (Fin 5 → Fin 2) // ∀ j : Fin 4, rho5 w j = 0} = 34 := by
  decide +kernel

/-- From the definition alone: `Z₅(f) = 34`. -/
theorem Zn_five : Zn 5 = 34 := by
  unfold Zn
  rw [Nat.card_congr (Equiv.subtypeEquivRight dvd_five_iff), Nat.card_eq_fintype_card]
  exact count_five

end CoincidenceCount
