module
public import CoincidenceCount.Rows.Row1
public import CoincidenceCount.Rows.Row2
public import CoincidenceCount.Rows.Row3

@[expose] public section
/-!
# CoincidenceCount.Rows.Unique

WHICH ROOT.  The three row theorems `Row1.Zn_lt`, `Row2.Zn_lt`, `Row3.Zn_lt` are stated for EVERY positive
root `β` of `f` in a linearly ordered field.  This file shows that the hypothesis names one number: in any
linearly ordered field two positive roots of `f` are equal (`pos_root_unique`), and in `ℝ` the positive
root lies in the bracket of `exists_pos_root` (`pos_real_root_bracket`).  The builder's `β` (its largest
real root, bracketed in (1.5, 1.6), (1.1, 1.2), (1.2, 1.3) for the three rows) is therefore that number.
Not used by the row theorems.
-/

namespace CoincidenceCount

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Row 1: a positive root of `X⁴ − X³ − X² + X − 1 = X(1 − X)(1 − X²) − 1` is larger than `1`. -/
theorem Row1.root_gt_one (x : K) (hx : 0 < x) (h : x ^ 4 - x ^ 3 - x ^ 2 + x - 1 = 0) : 1 < x := by
  by_contra hcon
  have hle : x ≤ 1 := not_lt.mp hcon
  have ha : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hb0 : 0 ≤ 1 - x ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hle) (by linarith : (0 : K) ≤ 1 + x)]
  have hb1 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
  have hab : x * (1 - x) * (1 - x ^ 2) ≤ 1 / 4 * 1 := mul_le_mul ha hb1 hb0 (by norm_num)
  have e : x ^ 4 - x ^ 3 - x ^ 2 + x - 1 = x * (1 - x) * (1 - x ^ 2) - 1 := by ring
  rw [e] at h
  linarith

/-- Row 1: the positive root is unique, in any linearly ordered field. -/
theorem Row1.pos_root_unique (x y : K) (hx : 0 < x) (hy : 0 < y)
    (fx : x ^ 4 - x ^ 3 - x ^ 2 + x - 1 = 0) (fy : y ^ 4 - y ^ 3 - y ^ 2 + y - 1 = 0) : x = y := by
  have hx1 := Row1.root_gt_one x hx fx
  have hy1 := Row1.root_gt_one y hy fy
  have t1 : 0 ≤ y ^ 2 * (y - 1) := mul_nonneg (sq_nonneg y) (by linarith)
  have t2 : 0 ≤ x ^ 2 * (x - 1) := mul_nonneg (sq_nonneg x) (by linarith)
  have t3 : 0 ≤ y * x * (y - 1) := mul_nonneg (mul_nonneg hy.le hx.le) (by linarith)
  have t40 : 0 < (y - 1) * (x + 1) := mul_pos (by linarith) (by linarith)
  have t4 : 0 < (x - 1) * (y * (x + 1) - 1) := mul_pos (by linarith) (by linarith)
  have hQ : 0 < y ^ 2 * (y - 1) + x ^ 2 * (x - 1) + y * x * (y - 1)
      + (x - 1) * (y * (x + 1) - 1) := by linarith
  have key : (y - x) * (y ^ 2 * (y - 1) + x ^ 2 * (x - 1) + y * x * (y - 1)
      + (x - 1) * (y * (x + 1) - 1)) = 0 := by
    linear_combination fy - fx
  rcases mul_eq_zero.mp key with h | h
  · linarith
  · linarith

/-- Row 2: the positive root of `X⁴ + X³ − X² − X − 1` is unique, in any linearly ordered field. -/
theorem Row2.pos_root_unique (x y : K) (hx : 0 < x) (hy : 0 < y)
    (fx : x ^ 4 + x ^ 3 - x ^ 2 - x - 1 = 0) (fy : y ^ 4 + y ^ 3 - y ^ 2 - y - 1 = 0) : x = y := by
  have hP : 0 < x ^ 2 * y ^ 2 * (x + y) + x ^ 2 * y ^ 2 + x * y + (x + y) := by positivity
  have key : (y - x) * (x ^ 2 * y ^ 2 * (x + y) + x ^ 2 * y ^ 2 + x * y + (x + y)) = 0 := by
    linear_combination x ^ 2 * fy - y ^ 2 * fx
  rcases mul_eq_zero.mp key with h | h
  · linarith
  · linarith

/-- Row 3: the positive root of `X⁴ − X² − 1` is unique, in any linearly ordered field. -/
theorem Row3.pos_root_unique (x y : K) (hx : 0 < x) (hy : 0 < y)
    (fx : x ^ 4 - x ^ 2 - 1 = 0) (fy : y ^ 4 - y ^ 2 - 1 = 0) : x = y := by
  have hP : 0 < (y + x) * (x ^ 2 * y ^ 2 + 1) := by positivity
  have key : (y - x) * ((y + x) * (x ^ 2 * y ^ 2 + 1)) = 0 := by
    linear_combination x ^ 2 * fy - y ^ 2 * fx
  rcases mul_eq_zero.mp key with h | h
  · linarith
  · linarith

end

/-- Row 1: every positive real root of `f` lies in `[1.512876, 1.512877]`. -/
theorem Row1.pos_real_root_bracket (β : ℝ) (hβ : 0 < β) (h : β ^ 4 - β ^ 3 - β ^ 2 + β - 1 = 0) :
    (1512876 : ℝ) ≤ 1000000 * β ∧ 1000000 * β ≤ 1512877 := by
  obtain ⟨b, h1, h2, h3⟩ := Row1.exists_pos_root
  have hb : (0 : ℝ) < b := by linarith
  rw [Row1.pos_root_unique β b hβ hb h h3]
  exact ⟨h1, h2⟩

/-- Row 2: every positive real root of `f` lies in `[1.178724, 1.178725]`. -/
theorem Row2.pos_real_root_bracket (β : ℝ) (hβ : 0 < β) (h : β ^ 4 + β ^ 3 - β ^ 2 - β - 1 = 0) :
    (1178724 : ℝ) ≤ 1000000 * β ∧ 1000000 * β ≤ 1178725 := by
  obtain ⟨b, h1, h2, h3⟩ := Row2.exists_pos_root
  have hb : (0 : ℝ) < b := by linarith
  rw [Row2.pos_root_unique β b hβ hb h h3]
  exact ⟨h1, h2⟩

/-- Row 3: every positive real root of `f` lies in `[1.272019, 1.272020]`. -/
theorem Row3.pos_real_root_bracket (β : ℝ) (hβ : 0 < β) (h : β ^ 4 - β ^ 2 - 1 = 0) :
    (1272019 : ℝ) ≤ 1000000 * β ∧ 1000000 * β ≤ 1272020 := by
  obtain ⟨b, h1, h2, h3⟩ := Row3.exists_pos_root
  have hb : (0 : ℝ) < b := by linarith
  rw [Row3.pos_root_unique β b hβ hb h h3]
  exact ⟨h1, h2⟩

end CoincidenceCount
