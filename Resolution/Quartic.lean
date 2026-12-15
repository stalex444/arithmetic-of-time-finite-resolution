module
public import Resolution.Decay
public import CoincidenceCount.Rows.RowQ
@[expose] public section
open Polynomial CoincidenceCount
namespace Resolution

theorem fadeQ (x : ℝ) (hx : 0 < x) (hf : x ^ 4 - x - 1 = 0) :
    Fades x (885/1000) := by
  obtain ⟨hl,hu⟩ := RowQ.pos_real_root_bracket x hx hf
  have hβ : 7 ≤ 6*x := by linarith
  have hm : Monic (X ^ 4 - X - 1 : ℤ[X]) := by monicity!
  have hi : Irreducible (X ^ 4 - X - 1 : ℤ[X]) := by
    apply irreducible_four _ hm (by compute_degree!)
    all_goals norm_num [coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_one]
  have hz : aeval x (X ^ 4 - X - 1 : ℤ[X]) = 0 := by simp [hf]
  refine via_count _ x _ RowQ.p RowQ.q hβ hm hi hz (by decide +kernel) RowQ.Zn_le ?_
  have hμ := (lt_div_iff₀ hx).mp (RowQ.mu_margin x hx hf)
  linarith
end Resolution
