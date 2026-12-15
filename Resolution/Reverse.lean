module
public import Resolution.Decay
@[expose] public section
open Polynomial Finset
noncomputable section
namespace Resolution

/-- Complement the bits in odd positions before reversing the word. -/
def turn (n : ℕ) : Word n ≃ Word n where
  toFun u i := if Even i.rev.val then u i.rev else (u i.rev).rev
  invFun u i := if Even i.val then u i.rev else (u i.rev).rev
  left_inv u := by funext i; simp only [Fin.rev_rev]; split <;> simp_all
  right_inv u := by funext i; simp only [Fin.rev_rev]; split <;> simp_all

theorem turn_bit {n : ℕ} (u v : Word n) (i : Fin n) :
    ((turn n u i.rev).val : ℝ) - (turn n v i.rev).val =
    (-1:ℝ)^i.val * ((u i).val - ((v i).val : ℝ)) := by
  simp only [turn, Equiv.coe_fn_mk, Fin.rev_rev]
  split
  · rename_i h
    rw [h.neg_one_pow,one_mul]
  · rename_i h
    rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]
    generalize u i = a
    generalize v i = b
    fin_cases a <;> fin_cases b <;> norm_num [Fin.val_rev]

theorem turn_gap (s : ℝ) (hs : 0 < s) {n : ℕ} (u v : Word n) :
    value s (turn n u) - value s (turn n v) =
      s^n * ∑ i : Fin n, (((u i).val : ℝ) - (v i).val) * (-1/s)^i.val := by
  unfold value
  rw [← mul_sub, ← sum_sub_distrib, ← Equiv.sum_comp Fin.revPerm, mul_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Fin.revPerm_apply]
  rw [← sub_mul, turn_bit, div_pow]
  have h : s^n = s^i.val * s^i.rev.val * s := by
    rw [← pow_add, ← pow_succ, show i.val + i.rev.val + 1 = n by rw [Fin.val_rev]; omega]
  rw [h]
  field_simp

theorem conjugate_zero (a b : ℝ) (ha : a^4-a-1 = 0) (hb : b^4-b-1 = 0)
    (g : ℤ[X]) (hg : aeval a g = 0) : aeval b g = 0 := by
  let f : ℤ[X] := X^4-X-1
  have hm : f.Monic := by unfold f; monicity!
  have hi : Irreducible f := by
    apply irreducible_four _ hm (by unfold f; compute_degree!)
    all_goals norm_num [f, coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_one]
  have hx : aeval a f = 0 := by simp [f,ha]
  have hy : aeval b f = 0 := by simp [f,hb]
  have hint : IsIntegral ℤ a := ⟨_,hm,hx⟩
  have hd : f ∣ minpoly ℤ a :=
    (minpoly.irreducible hint).dvd_symm hi (minpoly.isIntegrallyClosed_dvd hint hx)
  exact aeval_eq_zero_of_dvd_aeval_eq_zero
    (dvd_trans hd (minpoly.isIntegrallyClosed_dvd hint hg)) hy

theorem turn_iff (x s : ℝ) (hx : 0 < x) (fx : x^4-x-1=0)
    (hs : 0 < s) (fs : s^4-s^3-1=0) {n : ℕ} (u v : Word n) :
    value x u = value x v ↔ value s (turn n u) = value s (turn n v) := by
  let g : ℤ[X] := ∑ i : Fin n, C (((u i : ℕ) : ℤ) - ((v i : ℕ) : ℤ)) * X ^ i.val
  have h (z : ℝ) : aeval z g =
      ∑ i : Fin n, (((u i).val : ℝ) - (v i).val) * z^i.val := by
    simp only [g, map_sum, map_mul, aeval_C, map_pow, aeval_X, map_sub, algebraMap.coe_natCast]
  have ha : value x u - value x v = x * aeval x g := by
    simp only [value,h,sub_mul,sum_sub_distrib,mul_sub]
  have hb : (-1/s)^4 - (-1/s) - 1 = 0 := by
    field_simp
    nlinarith
  rw [← sub_eq_zero, ha, ← sub_eq_zero (a := value s _), turn_gap s hs, ← h,
      mul_eq_zero, mul_eq_zero, or_iff_right hx.ne', or_iff_right (pow_ne_zero n hs.ne')]
  exact ⟨conjugate_zero _ _ fx hb g, conjugate_zero _ _ hb fx g⟩

theorem match_count (x s : ℝ) (hx : 0 < x) (fx : x^4-x-1=0)
    (hs : 0 < s) (fs : s^4-s^3-1=0) (n : ℕ) : exactP x n = exactP s n := by
  have e : {w : Word n × Word n // value x w.1 = value x w.2} ≃
      {w : Word n × Word n // value s w.1 = value s w.2} :=
    Equiv.subtypeEquiv ((turn n).prodCongr (turn n))
      (fun w => turn_iff x s hx fx hs fs w.1 w.2)
  unfold exactP
  rw [Nat.card_congr e]

end Resolution
