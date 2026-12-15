module
public import CoincidenceCount.Gen.ZnOf
public import CoincidenceCount.ZnSmall

@[expose] public section
/-!
# CoincidenceCount.Gen.Small

SMALL VALUES FROM THE DEFINITION, for any monic quartic `quartic c`.  Imports only CoincidenceCount/Gen/ZnOf.lean and
CoincidenceCount/ZnSmall.lean (for `coeff_digits` and `dg`, which never mention `f`): no graph, no step, no certificate.
  * `ZnOf (quartic c) n = 2 ^ n` for `n ≤ 4` (true for every monic quartic: does not test `c`).
  * `ZnOf (quartic c) 5` is the number of pairs of 0/1 words of length 5 whose remainder `rho5G c` is zero;
    this depends on `c`.  A row then counts the 1024 pairs by `decide +kernel`.
-/

open Polynomial

namespace CoincidenceCount

/-! ## Small values from the definition (monic quartics) -/

theorem quartic_dvd_digits_iff (c : ℤ × ℤ × ℤ × ℤ) (n : ℕ) (hn : n ≤ 4) (a : Fin n → ℤ) :
    quartic c ∣ ∑ k : Fin n, C (a k) * X ^ (k : ℕ) ↔ ∀ j : Fin n, a j = 0 := by
  constructor
  · intro h j
    have hzero : ∑ k : Fin n, C (a k) * X ^ (k : ℕ) = 0 := by
      by_contra hne
      have hdeg : (∑ k : Fin n, C (a k) * X ^ (k : ℕ)).degree < (n : WithBot ℕ) :=
        degree_sum_fin_lt a
      have hnat : (∑ k : Fin n, C (a k) * X ^ (k : ℕ)).natDegree < n :=
        (natDegree_lt_iff_degree_lt hne).2 hdeg
      have hlt : (∑ k : Fin n, C (a k) * X ^ (k : ℕ)).natDegree < (quartic c).natDegree := by
        rw [quartic_natDegree]
        omega
      exact (quartic_monic c).not_dvd_of_natDegree_lt hne hlt h
    have hj := coeff_digits n a j
    rw [hzero, coeff_zero] at hj
    exact hj.symm
  · intro h
    have hzero : ∑ k : Fin n, C (a k) * X ^ (k : ℕ) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [h k, map_zero, zero_mul]
    rw [hzero]
    exact dvd_zero _

theorem quartic_dvd_iff_eq_of_le_four (c : ℤ × ℤ × ℤ × ℤ) (n : ℕ) (hn : n ≤ 4)
    (w : (Fin n → Fin 2) × (Fin n → Fin 2)) :
    quartic c ∣ ∑ k : Fin n, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)
      ↔ w.1 = w.2 := by
  rw [quartic_dvd_digits_iff c n hn (fun k => ((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ))]
  constructor
  · intro h
    funext j
    have hj := h j
    apply Fin.ext
    omega
  · intro h j
    rw [h]
    exact sub_self _

theorem ZnOf_quartic_of_le_four (c : ℤ × ℤ × ℤ × ℤ) (n : ℕ) (hn : n ≤ 4) : ZnOf (quartic c) n = 2 ^ n := by
  unfold ZnOf
  have e : {w : (Fin n → Fin 2) × (Fin n → Fin 2) //
      quartic c ∣ ∑ k : Fin n, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)}
      ≃ (Fin n → Fin 2) :=
    { toFun := fun w => w.1.1
      invFun := fun u => ⟨(u, u), (quartic_dvd_iff_eq_of_le_four c n hn (u, u)).2 rfl⟩
      left_inv := by
        rintro ⟨⟨u, v⟩, h⟩
        have huv : u = v := (quartic_dvd_iff_eq_of_le_four c n hn (u, v)).1 h
        subst huv
        rfl
      right_inv := fun u => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp

theorem five_decompG (c : ℤ × ℤ × ℤ × ℤ) (d : Fin 5 → ℤ) :
    ∑ k : Fin 5, C (d k) * X ^ (k : ℕ)
      = C (d 4) * quartic c + ∑ k : Fin 4,
          C ((![d 0 - c.1 * d 4, d 1 - c.2.1 * d 4, d 2 - c.2.2.1 * d 4,
              d 3 - c.2.2.2 * d 4] : Fin 4 → ℤ) k) * X ^ (k : ℕ) := by
  rw [Fin.sum_univ_five, Fin.sum_univ_four]
  unfold quartic
  simp
  ring

def rho5G (c : ℤ × ℤ × ℤ × ℤ) (w : (Fin 5 → Fin 2) × (Fin 5 → Fin 2)) : Fin 4 → ℤ :=
  ![dg w 0 - c.1 * dg w 4, dg w 1 - c.2.1 * dg w 4, dg w 2 - c.2.2.1 * dg w 4,
    dg w 3 - c.2.2.2 * dg w 4]

theorem quartic_dvd_five_iff (c : ℤ × ℤ × ℤ × ℤ) (w : (Fin 5 → Fin 2) × (Fin 5 → Fin 2)) :
    quartic c ∣ ∑ k : Fin 5, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)
      ↔ ∀ j : Fin 4, rho5G c w j = 0 := by
  have h := five_decompG c (dg w)
  have h' : ∑ k : Fin 5, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)
      = C (dg w 4) * quartic c + ∑ k : Fin 4, C (rho5G c w k) * X ^ (k : ℕ) := h
  rw [h', dvd_add_right (dvd_mul_left (quartic c) (C (dg w 4)))]
  exact quartic_dvd_digits_iff c 4 le_rfl (rho5G c w)

theorem ZnOf_quartic_five (c : ℤ × ℤ × ℤ × ℤ) :
    ZnOf (quartic c) 5
      = Fintype.card {w : (Fin 5 → Fin 2) × (Fin 5 → Fin 2) // ∀ j : Fin 4, rho5G c w j = 0} := by
  unfold ZnOf
  rw [Nat.card_congr (Equiv.subtypeEquivRight (quartic_dvd_five_iff c)),
    Nat.card_eq_fintype_card]

end CoincidenceCount
