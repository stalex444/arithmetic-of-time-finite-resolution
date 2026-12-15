module
public import Resolution.Decay
public import CoincidenceCount.Rows.Unique
public import CoincidenceCount.Assembly
@[expose] public section
open Polynomial CoincidenceCount
namespace Resolution

-- The Row9 uniqueness argument is excerpted from the earlier eleven rows.
section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A positive root of `X⁴ − X³ + X² − X − 1 = X(X − 1)(X² + 1) − 1` is larger than `1`. -/
theorem Row9.root_gt_one (x : K) (hx : 0 < x) (h : x ^ 4 - x ^ 3 + x ^ 2 - x - 1 = 0) : 1 < x := by
  by_contra hcon
  have hle : x ≤ 1 := not_lt.mp hcon
  have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx.le (sub_nonneg.2 hle)
  have h2 : 0 ≤ x * (1 - x) * (x ^ 2 + 1) := mul_nonneg h1 (by positivity)
  have e : x * (1 - x) * (x ^ 2 + 1) = -(x ^ 4 - x ^ 3 + x ^ 2 - x) := by ring
  linarith

/-- The 9-state row: the positive root of `X⁴ − X³ + X² − X − 1` is unique, in any linearly ordered field. -/
theorem Row9.pos_root_unique (x y : K) (hx : 0 < x) (hy : 0 < y)
    (fx : x ^ 4 - x ^ 3 + x ^ 2 - x - 1 = 0) (fy : y ^ 4 - y ^ 3 + y ^ 2 - y - 1 = 0) : x = y := by
  have hx1 := Row9.root_gt_one x hx fx
  have hy1 := Row9.root_gt_one y hy fy
  have t1 : 0 < y ^ 2 * (y - 1) := mul_pos (by positivity) (by linarith)
  have t2 : 0 < x ^ 2 * (x - 1) := mul_pos (by positivity) (by linarith)
  have t3 : 0 < y * x * (x + y - 1) := mul_pos (mul_pos hy hx) (by linarith)
  have hQ : 0 < y ^ 2 * (y - 1) + x ^ 2 * (x - 1) + y * x * (x + y - 1) + (x + y - 1) := by linarith
  have key : (y - x) * (y ^ 2 * (y - 1) + x ^ 2 * (x - 1) + y * x * (x + y - 1) + (x + y - 1)) = 0 := by
    linear_combination fy - fx
  rcases mul_eq_zero.mp key with h | h
  · linarith
  · linarith

end


theorem walk_bracket (x : ℝ) (hx : 0 < x) (hf : x ^ 4 - x ^ 3 + x ^ 2 - x - 1 = 0) :
    (1290648 : ℝ) ≤ 1000000*x ∧ 1000000*x ≤ 1290649 := by
  obtain ⟨y,hl,hu,hy⟩ := exists_rootR
  rw [Row9.pos_root_unique x y hx (by linarith) hf hy]
  exact ⟨hl,hu⟩


theorem fade1 (x : ℝ) (hx : 0 < x) (hf : x ^ 4 - x ^ 3 - x ^ 2 + x - 1 = 0) :
    Fades x (853/1000) := by
  obtain ⟨hl,hu⟩ := Row1.pos_real_root_bracket x hx hf
  have hβ : 7 ≤ 6*x := by linarith
  have hm : Monic (X ^ 4 - X ^ 3 - X ^ 2 + X - 1 : ℤ[X]) := by monicity!
  have hi : Irreducible (X ^ 4 - X ^ 3 - X ^ 2 + X - 1 : ℤ[X]) := by
    apply irreducible_four _ hm (by compute_degree!)
    all_goals norm_num [coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_one]
  have hz : aeval x (X ^ 4 - X ^ 3 - X ^ 2 + X - 1 : ℤ[X]) = 0 := by simp [hf]
  refine via_count _ x _ Row1.p Row1.q hβ hm hi hz (by decide +kernel) Row1.Zn_le ?_
  norm_num [Row1.p,Row1.q]
  linarith

theorem fade9 (x : ℝ) (hx : 0 < x) (hf : x ^ 4 - x ^ 3 + x ^ 2 - x - 1 = 0) :
    Fades x (682/1000) := by
  obtain ⟨hl,hu⟩ := walk_bracket x hx hf
  have hβ : 7 ≤ 6*x := by linarith
  have hm : Monic (X ^ 4 - X ^ 3 + X ^ 2 - X - 1 : ℤ[X]) := by monicity!
  have hi : Irreducible (X ^ 4 - X ^ 3 + X ^ 2 - X - 1 : ℤ[X]) := by
    apply irreducible_four _ hm (by compute_degree!)
    all_goals norm_num [coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_one]
  have hz : aeval x (X ^ 4 - X ^ 3 + X ^ 2 - X - 1 : ℤ[X]) = 0 := by simp [hf]
  refine via_count _ x _ 545 258 hβ hm hi hz (by decide +kernel) (fun n => by change 258^n * Zn n ≤ 545^n; rw [Zn_eq_walk9]; exact walk9_le_mu_nat n 0) ?_
  norm_num
  linarith

theorem fade3 (x : ℝ) (hx : 0 < x) (hf : x ^ 4 - x ^ 2 - 1 = 0) :
    Fades x (790/1000) := by
  obtain ⟨hl,hu⟩ := Row3.pos_real_root_bracket x hx hf
  have hβ : 7 ≤ 6*x := by linarith
  have hm : Monic (X ^ 4 - X ^ 2 - 1 : ℤ[X]) := by monicity!
  have hi : Irreducible (X ^ 4 - X ^ 2 - 1 : ℤ[X]) := by
    apply irreducible_four _ hm (by compute_degree!)
    all_goals norm_num [coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_one]
  have hz : aeval x (X ^ 4 - X ^ 2 - 1 : ℤ[X]) = 0 := by simp [hf]
  refine via_count _ x _ Row3.p Row3.q hβ hm hi hz (by decide +kernel) Row3.Zn_le ?_
  norm_num [Row3.p,Row3.q]
  linarith

theorem fade2 (x : ℝ) (hx : 0 < x) (hf : x ^ 4 + x ^ 3 - x ^ 2 - x - 1 = 0) :
    Fades x (664/1000) := by
  obtain ⟨hl,hu⟩ := Row2.pos_real_root_bracket x hx hf
  have hβ : 7 ≤ 6*x := by linarith
  have hm : Monic (X ^ 4 + X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) := by monicity!
  have hi : Irreducible (X ^ 4 + X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) := by
    apply irreducible_four _ hm (by compute_degree!)
    all_goals norm_num [coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_one]
  have hz : aeval x (X ^ 4 + X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) = 0 := by simp [hf]
  refine via_count _ x _ Row2.p Row2.q hβ hm hi hz (by decide +kernel) Row2.Zn_le ?_
  norm_num [Row2.p,Row2.q]
  linarith
end Resolution
