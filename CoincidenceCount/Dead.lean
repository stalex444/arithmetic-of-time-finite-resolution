module
public import CoincidenceCount.Count

@[expose] public section
/-!
# CoincidenceCount.Dead

The constants and the trap list were produced by a script outside this repository; the proofs are written
by hand.

NEVER RETURNS.  A state of the full graph that is a successor of one of the nine states and is not
itself one of the nine can never reach `0`: `boundary_never_returns`.

Both archimedean routes are used, each with one general lemma:
  * real root: `real_route` (for a root `β > 1`, `(β − 1)·|s(β)| > 1` is preserved by every step);
  * the complex pair, over `ℝ` and without `ℂ`: `Npair_step` (for the quadratic factor
    `X² − tX + m` of `f`, the form `N = a²m + abt + b²` of the remainder `aX + b` satisfies
    `N > K ⟹ N' > K` when `(m−1)K ≥ 1` and `((m−1)K − 1)² ≥ 4K`).
The fourteen boundary states are NOT killed directly by either test.  They are discharged through a
finite closure: the list `trap` (146 states), every successor of which is again in `trap` or is
killed by a computable integer interval check (`checkR`, `checkP`) with a soundness lemma
(`checkR_sound`, `checkP_sound`).  The two finite checks are `decide +kernel`.
-/

namespace CoincidenceCount

/-! ### The real route: one general lemma -/

/-- The value of a state at a real number `β`. -/
def evR (β : ℝ) (s : St) : ℝ := s.1 + s.2.1 * β + s.2.2.1 * β ^ 2 + s.2.2.2 * β ^ 3

theorem evR_step (β : ℝ) (hroot : β ^ 4 - β ^ 3 + β ^ 2 - β - 1 = 0) (s : St) (d : ℤ) :
    evR β (step s d) = β * evR β s + d := by
  obtain ⟨a, b, c, e⟩ := s
  simp only [evR, step, stepX]
  push_cast
  linear_combination (-(e : ℝ)) * hroot

theorem evR_neg (β : ℝ) (s : St) : evR β (-s) = -evR β s := by
  obtain ⟨a, b, c, e⟩ := s
  simp only [evR, Prod.neg_mk]
  push_cast
  ring

/-- Real route, general lemma.  For a root `β > 1` of `f`, a state with `(β − 1)·|s(β)| > 1`
(that is `|s(β)| > 1/(β − 1)`) keeps that property after every step with digit `0`, `1` or `−1`. -/
theorem real_route (β : ℝ) (hβ : 1 < β) (hroot : β ^ 4 - β ^ 3 + β ^ 2 - β - 1 = 0)
    (s : St) (d : ℤ) (hd : d = 0 ∨ d = 1 ∨ d = -1)
    (h : 1 < (β - 1) * |evR β s|) : 1 < (β - 1) * |evR β (step s d)| := by
  rw [evR_step β hroot]
  have hd1 : |(d : ℝ)| ≤ 1 := by
    rcases hd with rfl | rfl | rfl <;> norm_num
  have h0 : (0 : ℝ) < β := by linarith
  have h1 : β * |evR β s| - 1 ≤ |β * evR β s + d| := by
    have h3 := abs_sub_abs_le_abs_sub (β * evR β s) (-(d : ℝ))
    rw [abs_mul, abs_of_pos h0, abs_neg, sub_neg_eq_add] at h3
    linarith
  have hpos : 0 < β - 1 := by linarith
  have h2 : |evR β s| < |β * evR β s + d| := by nlinarith
  have h4 := mul_lt_mul_of_pos_left h2 hpos
  linarith

/-! ### The complex pair, over `ℝ`: the quadratic factor `X² − tX + m` -/

/-- Remainder of a state modulo `X² − tX + m`: the coefficient of `X`. -/
def prA (t m : ℝ) (s : St) : ℝ := s.2.1 + s.2.2.1 * t + s.2.2.2 * (t ^ 2 - m)

/-- Remainder of a state modulo `X² − tX + m`: the constant coefficient. -/
def prB (t m : ℝ) (s : St) : ℝ := s.1 - s.2.2.1 * m - s.2.2.2 * (t * m)

/-- The norm form of `aX + b` modulo `X² − tX + m` (it is `|a z + b|²` for a complex root `z`). -/
def Nf (t m a b : ℝ) : ℝ := a ^ 2 * m + a * b * t + b ^ 2

/-- The norm form of a state. -/
def Npair (t m : ℝ) (s : St) : ℝ := Nf t m (prA t m s) (prB t m s)

theorem prA_step (t m : ℝ) (R1 : t ^ 3 - 2 * t * m - t ^ 2 + m + t - 1 = 0) (s : St) (d : ℤ) :
    prA t m (step s d) = prA t m s * t + prB t m s := by
  obtain ⟨a, b, c, e⟩ := s
  simp only [prA, prB, step, stepX]
  push_cast
  linear_combination (-(e : ℝ)) * R1

theorem prB_step (t m : ℝ) (R2 : -(m * t ^ 2) + m ^ 2 + t * m - m - 1 = 0) (s : St) (d : ℤ) :
    prB t m (step s d) = -(prA t m s * m) + d := by
  obtain ⟨a, b, c, e⟩ := s
  simp only [prA, prB, step, stepX]
  push_cast
  linear_combination (-(e : ℝ)) * R2

theorem pair_aux (K y L g : ℝ) (hg0 : 0 ≤ g) (hgy : g < y - K - 1) (hK2 : 4 * K ≤ g ^ 2)
    (hL : L ^ 2 ≤ 4 * y) : K < y + L + 1 ∧ K < y - L + 1 := by
  have hz2 : g ^ 2 < (y - K - 1) ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 hgy) (by linarith : (0 : ℝ) < y - K - 1 + g)]
  constructor
  · by_contra hcon
    have hA : y - K + 1 ≤ -L := by linarith [not_lt.mp hcon]
    have hB : (y - K + 1) ^ 2 ≤ L ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hA) (by linarith : (0 : ℝ) ≤ -L + (y - K + 1))]
    nlinarith
  · by_contra hcon
    have hA : y - K + 1 ≤ L := by linarith [not_lt.mp hcon]
    have hB : (y - K + 1) ^ 2 ≤ L ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hA) (by linarith : (0 : ℝ) ≤ L + (y - K + 1))]
    nlinarith

/-- One step on the remainder `(a, b) ↦ (a t + b, −a m + d)`, for the three digits. -/
theorem Nf_step (t m K a b : ℝ) (hdisc : t ^ 2 ≤ 4 * m) (hK1 : 1 ≤ (m - 1) * K)
    (hK2 : 4 * K ≤ ((m - 1) * K - 1) ^ 2) (hm : 0 < m) (h : K < Nf t m a b) :
    K < Nf t m (a * t + b) (-(a * m) + 0) ∧ K < Nf t m (a * t + b) (-(a * m) + 1)
      ∧ K < Nf t m (a * t + b) (-(a * m) + -1) := by
  unfold Nf at h ⊢
  have hL : ((a * t + b) * t - 2 * (a * m)) ^ 2 ≤ 4 * (m * (a ^ 2 * m + a * b * t + b ^ 2)) := by
    nlinarith [mul_nonneg (sq_nonneg (a * t + b)) (sub_nonneg.2 hdisc)]
  have hy : m * K < m * (a ^ 2 * m + a * b * t + b ^ 2) := mul_lt_mul_of_pos_left h hm
  have hgy : (m - 1) * K - 1 < m * (a ^ 2 * m + a * b * t + b ^ 2) - K - 1 := by linarith
  obtain ⟨h1, h2⟩ := pair_aux K (m * (a ^ 2 * m + a * b * t + b ^ 2))
    ((a * t + b) * t - 2 * (a * m)) ((m - 1) * K - 1) (by linarith) hgy hK2 hL
  have e0 : (a * t + b) ^ 2 * m + (a * t + b) * (-(a * m) + 0) * t + (-(a * m) + 0) ^ 2
      = m * (a ^ 2 * m + a * b * t + b ^ 2) := by ring
  have e1 : (a * t + b) ^ 2 * m + (a * t + b) * (-(a * m) + 1) * t + (-(a * m) + 1) ^ 2
      = m * (a ^ 2 * m + a * b * t + b ^ 2) + ((a * t + b) * t - 2 * (a * m)) + 1 := by ring
  have e2 : (a * t + b) ^ 2 * m + (a * t + b) * (-(a * m) + -1) * t + (-(a * m) + -1) ^ 2
      = m * (a ^ 2 * m + a * b * t + b ^ 2) - ((a * t + b) * t - 2 * (a * m)) + 1 := by ring
  rw [e0, e1, e2]
  exact ⟨by linarith, h1, h2⟩

/-- Pair route, general lemma.  If `X² − tX + m` divides `f` (the relations `R1`, `R2`), has no real
root (`t² ≤ 4m`), and `K` satisfies `(m−1)K ≥ 1`, `((m−1)K − 1)² ≥ 4K`, then a state with norm form
`> K` keeps that property after every step with digit `0`, `1` or `−1`. -/
theorem Npair_step (t m K : ℝ) (R1 : t ^ 3 - 2 * t * m - t ^ 2 + m + t - 1 = 0)
    (R2 : -(m * t ^ 2) + m ^ 2 + t * m - m - 1 = 0) (hdisc : t ^ 2 ≤ 4 * m)
    (hK1 : 1 ≤ (m - 1) * K) (hK2 : 4 * K ≤ ((m - 1) * K - 1) ^ 2) (hm : 0 < m)
    (s : St) (d : ℤ) (hd : d = 0 ∨ d = 1 ∨ d = -1) (h : K < Npair t m s) :
    K < Npair t m (step s d) := by
  unfold Npair at h ⊢
  rw [prA_step t m R1, prB_step t m R2]
  obtain ⟨h0, h1, h2⟩ := Nf_step t m K _ _ hdisc hK1 hK2 hm h
  rcases hd with rfl | rfl | rfl
  · rw [Int.cast_zero]; exact h0
  · rw [Int.cast_one]; exact h1
  · rw [Int.cast_neg, Int.cast_one]; exact h2

/-! ### Integer interval arithmetic (scale `10⁶`) -/

/-- A lower bound for `x · c` when `L ≤ c ≤ U`. -/
def mn (x L U : ℤ) : ℤ := min (x * L) (x * U)

theorem mn_le (x L U : ℤ) (c : ℝ) (hL : (L : ℝ) ≤ c) (hU : c ≤ (U : ℝ)) :
    ((mn x L U : ℤ) : ℝ) ≤ (x : ℝ) * c := by
  have h1 : ((mn x L U : ℤ) : ℝ) ≤ (x : ℝ) * (L : ℝ) := by
    have : mn x L U ≤ x * L := min_le_left _ _
    exact_mod_cast this
  have h2 : ((mn x L U : ℤ) : ℝ) ≤ (x : ℝ) * (U : ℝ) := by
    have : mn x L U ≤ x * U := min_le_right _ _
    exact_mod_cast this
  rcases le_total 0 (x : ℝ) with hx | hx
  · exact h1.trans (mul_le_mul_of_nonneg_left hL hx)
  · exact h2.trans (mul_le_mul_of_nonpos_left hU hx)

/-- Integer lower bound for `10⁶ · s(β)`, valid for `1.290648 ≤ β ≤ 1.290649`. -/
def loR (s : St) : ℤ :=
  1000000 * s.1 + mn s.2.1 1290648 1290649 + mn s.2.2.1 1665772 1665775 + mn s.2.2.2 2149925 2149931

/-- The real test, as an integer check: it certifies `(β − 1)·|s(β)| > 1`. -/
def checkR (s : St) : Bool := decide (3440588 < loR s) || decide (3440588 < loR (-s))

theorem loR_le {β : ℝ} (hl : (1290648 : ℝ) ≤ 1000000 * β) (hh : 1000000 * β ≤ 1290649) (s : St) :
    ((loR s : ℤ) : ℝ) ≤ 1000000 * evR β s := by
  have h0 : (0 : ℝ) ≤ 1000000 * β := by linarith
  have h2l : (1290648 : ℝ) ^ 2 ≤ (1000000 * β) ^ 2 := pow_le_pow_left₀ (by norm_num) hl 2
  have h2h : (1000000 * β) ^ 2 ≤ (1290649 : ℝ) ^ 2 := pow_le_pow_left₀ h0 hh 2
  have h3l : (1290648 : ℝ) ^ 3 ≤ (1000000 * β) ^ 3 := pow_le_pow_left₀ (by norm_num) hl 3
  have h3h : (1000000 * β) ^ 3 ≤ (1290649 : ℝ) ^ 3 := pow_le_pow_left₀ h0 hh 3
  have m1 := mn_le s.2.1 1290648 1290649 (1000000 * β) (by push_cast; linarith) (by push_cast; linarith)
  have m2 := mn_le s.2.2.1 1665772 1665775 (1000000 * β ^ 2)
    (by push_cast; linarith) (by push_cast; linarith)
  have m3 := mn_le s.2.2.2 2149925 2149931 (1000000 * β ^ 3)
    (by push_cast; linarith) (by push_cast; linarith)
  unfold loR evR
  push_cast
  linarith

theorem checkR_sound {β : ℝ} (hl : (1290648 : ℝ) ≤ 1000000 * β) (hh : 1000000 * β ≤ 1290649) (s : St)
    (h : checkR s = true) : 1 < (β - 1) * |evR β s| := by
  have hβ1 : (0 : ℝ) < β - 1 := by linarith
  have key : ∀ s' : St, 3440588 < loR s' → 1 < (β - 1) * evR β s' := by
    intro s' hlt
    have h1 : (3440588 : ℝ) < ((loR s' : ℤ) : ℝ) := by exact_mod_cast hlt
    have h2 := loR_le hl hh s'
    have h3 : (3440588 : ℝ) < 1000000 * evR β s' := lt_of_lt_of_le h1 h2
    nlinarith [mul_lt_mul_of_pos_left h3 hβ1]
  unfold checkR at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact lt_of_lt_of_le (key s h) (mul_le_mul_of_nonneg_left (le_abs_self _) hβ1.le)
  · have h' := key (-s) h
    rw [evR_neg] at h'
    have habs : -evR β s ≤ |evR β s| := by
      rw [← abs_neg]
      exact le_abs_self _
    exact lt_of_lt_of_le h' (mul_le_mul_of_nonneg_left habs hβ1.le)

/-- Integer lower bound for `10⁶ · N(s)`, valid for `0.228141 ≤ t ≤ 0.228142`,
`1.493479 ≤ m ≤ 1.493489`. -/
def loP (s : St) : ℤ :=
  1000000 * (s.1 * s.1) + mn (s.2.1 * s.2.1) 1493479 1493489
    + mn (s.2.2.1 * s.2.2.1) 2230479 2230510
    + mn (s.2.2.2 * s.2.2.2) 3331174 3331242
    + mn (s.1 * s.2.1) 228141 228142
    + mn (s.1 * s.2.2.1) (-2934930) (-2934909)
    + mn (s.1 * s.2.2.2) (-1010309) (-1010296)
    + mn (s.2.1 * s.2.2.1) 340723 340728
    + mn (s.2.1 * s.2.2.2) (-4383286) (-4383224)
    + mn (s.2.2.1 * s.2.2.2) 508863 508873

/-- The pair test, as an integer check: it certifies `N(s) > 20.3`. -/
def checkP (s : St) : Bool := decide (20300000 < loP s)

theorem Npair_expand (t m : ℝ) (s : St) :
    Npair t m s = (((s.1 * s.1 : ℤ)) : ℝ)
      + m * (((s.2.1 * s.2.1 : ℤ)) : ℝ)
      + m ^ 2 * (((s.2.2.1 * s.2.2.1 : ℤ)) : ℝ)
      + m ^ 3 * (((s.2.2.2 * s.2.2.2 : ℤ)) : ℝ)
      + t * (((s.1 * s.2.1 : ℤ)) : ℝ)
      + (t ^ 2 - 2 * m) * (((s.1 * s.2.2.1 : ℤ)) : ℝ)
      + (t ^ 3 - 3 * t * m) * (((s.1 * s.2.2.2 : ℤ)) : ℝ)
      + (m * t) * (((s.2.1 * s.2.2.1 : ℤ)) : ℝ)
      + (m * t ^ 2 - 2 * m ^ 2) * (((s.2.1 * s.2.2.2 : ℤ)) : ℝ)
      + (m ^ 2 * t) * (((s.2.2.1 * s.2.2.2 : ℤ)) : ℝ) := by
  unfold Npair Nf prA prB
  push_cast
  ring

theorem loP_le {t m : ℝ} (htl : (228141 : ℝ) ≤ 1000000 * t) (hth : 1000000 * t ≤ 228142)
    (hml : (1493479 : ℝ) ≤ 1000000 * m) (hmh : 1000000 * m ≤ 1493489) (s : St) :
    ((loP s : ℤ) : ℝ) ≤ 1000000 * Npair t m s := by
  have hT0 : (0 : ℝ) ≤ 1000000 * t := by linarith
  have hM0 : (0 : ℝ) ≤ 1000000 * m := by linarith
  have hT2l : (228141 : ℝ) ^ 2 ≤ (1000000 * t) ^ 2 := pow_le_pow_left₀ (by norm_num) htl 2
  have hT2h : (1000000 * t) ^ 2 ≤ (228142 : ℝ) ^ 2 := pow_le_pow_left₀ hT0 hth 2
  have hT3l : (228141 : ℝ) ^ 3 ≤ (1000000 * t) ^ 3 := pow_le_pow_left₀ (by norm_num) htl 3
  have hT3h : (1000000 * t) ^ 3 ≤ (228142 : ℝ) ^ 3 := pow_le_pow_left₀ hT0 hth 3
  have hM2l : (1493479 : ℝ) ^ 2 ≤ (1000000 * m) ^ 2 := pow_le_pow_left₀ (by norm_num) hml 2
  have hM2h : (1000000 * m) ^ 2 ≤ (1493489 : ℝ) ^ 2 := pow_le_pow_left₀ hM0 hmh 2
  have hM3l : (1493479 : ℝ) ^ 3 ≤ (1000000 * m) ^ 3 := pow_le_pow_left₀ (by norm_num) hml 3
  have hM3h : (1000000 * m) ^ 3 ≤ (1493489 : ℝ) ^ 3 := pow_le_pow_left₀ hM0 hmh 3
  have hTMl : (228141 : ℝ) * 1493479 ≤ (1000000 * t) * (1000000 * m) :=
    mul_le_mul htl hml (by norm_num) hT0
  have hTMh : (1000000 * t) * (1000000 * m) ≤ (228142 : ℝ) * 1493489 :=
    mul_le_mul hth hmh hM0 (by norm_num)
  have hMT2l : (1493479 : ℝ) * (228141 : ℝ) ^ 2 ≤ (1000000 * m) * (1000000 * t) ^ 2 :=
    mul_le_mul hml hT2l (by norm_num) hM0
  have hMT2h : (1000000 * m) * (1000000 * t) ^ 2 ≤ (1493489 : ℝ) * (228142 : ℝ) ^ 2 :=
    mul_le_mul hmh hT2h (by positivity) (by norm_num)
  have hM2Tl : (1493479 : ℝ) ^ 2 * 228141 ≤ (1000000 * m) ^ 2 * (1000000 * t) :=
    mul_le_mul hM2l htl (by norm_num) (by positivity)
  have hM2Th : (1000000 * m) ^ 2 * (1000000 * t) ≤ (1493489 : ℝ) ^ 2 * 228142 :=
    mul_le_mul hM2h hth hT0 (by norm_num)
  have c11 := mn_le (s.2.1 * s.2.1) 1493479 1493489 (1000000 * m)
    (by push_cast; linarith) (by push_cast; linarith)
  have c22 := mn_le (s.2.2.1 * s.2.2.1) 2230479 2230510 (1000000 * m ^ 2)
    (by push_cast; linarith) (by push_cast; linarith)
  have c33 := mn_le (s.2.2.2 * s.2.2.2) 3331174 3331242 (1000000 * m ^ 3)
    (by push_cast; linarith) (by push_cast; linarith)
  have c01 := mn_le (s.1 * s.2.1) 228141 228142 (1000000 * t)
    (by push_cast; linarith) (by push_cast; linarith)
  have c02 := mn_le (s.1 * s.2.2.1) (-2934930) (-2934909) (1000000 * (t ^ 2 - 2 * m))
    (by push_cast; linarith) (by push_cast; linarith)
  have c03 := mn_le (s.1 * s.2.2.2) (-1010309) (-1010296) (1000000 * (t ^ 3 - 3 * t * m))
    (by push_cast; linarith) (by push_cast; linarith)
  have c12 := mn_le (s.2.1 * s.2.2.1) 340723 340728 (1000000 * (m * t))
    (by push_cast; linarith) (by push_cast; linarith)
  have c13 := mn_le (s.2.1 * s.2.2.2) (-4383286) (-4383224) (1000000 * (m * t ^ 2 - 2 * m ^ 2))
    (by push_cast; linarith) (by push_cast; linarith)
  have c23 := mn_le (s.2.2.1 * s.2.2.2) 508863 508873 (1000000 * (m ^ 2 * t))
    (by push_cast; linarith) (by push_cast; linarith)
  rw [Npair_expand]
  unfold loP
  push_cast at c11 c22 c33 c01 c02 c03 c12 c13 c23 ⊢
  linarith

theorem checkP_sound {t m : ℝ} (htl : (228141 : ℝ) ≤ 1000000 * t) (hth : 1000000 * t ≤ 228142)
    (hml : (1493479 : ℝ) ≤ 1000000 * m) (hmh : 1000000 * m ≤ 1493489) (s : St)
    (h : checkP s = true) : (203 / 10 : ℝ) < Npair t m s := by
  unfold checkP at h
  rw [decide_eq_true_eq] at h
  have h1 : (20300000 : ℝ) < ((loP s : ℤ) : ℝ) := by exact_mod_cast h
  have h2 := loP_le htl hth hml hmh s
  linarith

/-! ### The roots: existence with rational bounds (the only real analysis: two uses of the
intermediate value theorem) -/

/-- A real root `β` of `f` with `1.290648 ≤ β ≤ 1.290649`. -/
def RootR (β : ℝ) : Prop :=
  (1290648 : ℝ) ≤ 1000000 * β ∧ 1000000 * β ≤ 1290649 ∧ β ^ 4 - β ^ 3 + β ^ 2 - β - 1 = 0

/-- A real quadratic factor `X² − tX + m` of `f` (the relations are `f mod (X² − tX + m) = 0`) with
`0.228141 ≤ t ≤ 0.228142` and `1.493479 ≤ m ≤ 1.493489`. -/
def RootP (t m : ℝ) : Prop :=
  (228141 : ℝ) ≤ 1000000 * t ∧ 1000000 * t ≤ 228142 ∧ (1493479 : ℝ) ≤ 1000000 * m
    ∧ 1000000 * m ≤ 1493489 ∧ t ^ 3 - 2 * t * m - t ^ 2 + m + t - 1 = 0
    ∧ -(m * t ^ 2) + m ^ 2 + t * m - m - 1 = 0

theorem exists_rootR : ∃ β : ℝ, RootR β := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 4 - x ^ 3 + x ^ 2 - x - 1)
      (Set.Icc (1290648 / 1000000) (1290649 / 1000000)) := by fun_prop
  have h := intermediate_value_Icc (show (1290648 / 1000000 : ℝ) ≤ 1290649 / 1000000 by norm_num) hcont
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 4 - x ^ 3 + x ^ 2 - x - 1) (1290648 / 1000000))
      ((fun x : ℝ => x ^ 4 - x ^ 3 + x ^ 2 - x - 1) (1290649 / 1000000)) := by
    refine ⟨?_, ?_⟩ <;> norm_num
  obtain ⟨β, hβ, hβ0⟩ := h hmem
  have hl := hβ.1
  have hh := hβ.2
  exact ⟨β, by linarith, by linarith, hβ0⟩

/-- The resolvent: `t` is a root of `−t⁶ + 3t⁵ − 5t⁴ + 5t³ − 8t² + 6t − 1`. -/
theorem exists_resolvent_root : ∃ t : ℝ, (228141 / 1000000 : ℝ) ≤ t ∧ t ≤ 228142 / 1000000 ∧
    -t ^ 6 + 3 * t ^ 5 - 5 * t ^ 4 + 5 * t ^ 3 - 8 * t ^ 2 + 6 * t - 1 = 0 := by
  have hcont : ContinuousOn
      (fun x : ℝ => -x ^ 6 + 3 * x ^ 5 - 5 * x ^ 4 + 5 * x ^ 3 - 8 * x ^ 2 + 6 * x - 1)
      (Set.Icc (228141 / 1000000) (228142 / 1000000)) := by fun_prop
  have h := intermediate_value_Icc (show (228141 / 1000000 : ℝ) ≤ 228142 / 1000000 by norm_num) hcont
  have hmem : (0 : ℝ) ∈ Set.Icc
      ((fun x : ℝ => -x ^ 6 + 3 * x ^ 5 - 5 * x ^ 4 + 5 * x ^ 3 - 8 * x ^ 2 + 6 * x - 1)
        (228141 / 1000000))
      ((fun x : ℝ => -x ^ 6 + 3 * x ^ 5 - 5 * x ^ 4 + 5 * x ^ 3 - 8 * x ^ 2 + 6 * x - 1)
        (228142 / 1000000)) := by
    refine ⟨?_, ?_⟩ <;> norm_num
  obtain ⟨t, ht, ht0⟩ := h hmem
  exact ⟨t, ht.1, ht.2, ht0⟩

theorem exists_rootP : ∃ t m : ℝ, RootP t m := by
  obtain ⟨t, htl, hth, hG⟩ := exists_resolvent_root
  have hD : (0 : ℝ) < 1 - 2 * t := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m * (1 - 2 * t) = 1 - t + t ^ 2 - t ^ 3 :=
    ⟨(1 - t + t ^ 2 - t ^ 3) / (1 - 2 * t), div_mul_cancel₀ _ hD.ne'⟩
  have htl' : (228141 : ℝ) ≤ 1000000 * t := by linarith
  have hth' : 1000000 * t ≤ 228142 := by linarith
  have ht0 : (0 : ℝ) ≤ 1000000 * t := by linarith
  have h2l : (228141 : ℝ) ^ 2 ≤ (1000000 * t) ^ 2 := pow_le_pow_left₀ (by norm_num) htl' 2
  have h2h : (1000000 * t) ^ 2 ≤ (228142 : ℝ) ^ 2 := pow_le_pow_left₀ ht0 hth' 2
  have h3l : (228141 : ℝ) ^ 3 ≤ (1000000 * t) ^ 3 := pow_le_pow_left₀ (by norm_num) htl' 3
  have h3h : (1000000 * t) ^ 3 ≤ (228142 : ℝ) ^ 3 := pow_le_pow_left₀ ht0 hth' 3
  have hml : (1493479 : ℝ) ≤ 1000000 * m := by
    by_contra hcon
    have hcon' : 1000000 * m < 1493479 := not_le.mp hcon
    nlinarith [mul_pos (sub_pos.2 hcon') hD]
  have hmh : 1000000 * m ≤ 1493489 := by
    by_contra hcon
    have hcon' : (1493489 : ℝ) < 1000000 * m := not_le.mp hcon
    nlinarith [mul_pos (sub_pos.2 hcon') hD]
  refine ⟨t, m, htl', hth', hml, hmh, ?_, ?_⟩
  · linear_combination hm
  · have h2 : (1 - 2 * t) ^ 2 * (-(m * t ^ 2) + m ^ 2 + t * m - m - 1) = 0 := by
      linear_combination hG
        + (m * (1 - 2 * t) + (1 - t + t ^ 2 - t ^ 3) + (-t ^ 2 + t - 1) * (1 - 2 * t)) * hm
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hD.ne')

theorem rootP_facts {t m : ℝ} (h : RootP t m) :
    t ^ 2 ≤ 4 * m ∧ 0 < m ∧ 1 ≤ (m - 1) * (203 / 10)
      ∧ 4 * (203 / 10 : ℝ) ≤ ((m - 1) * (203 / 10) - 1) ^ 2 := by
  obtain ⟨htl, hth, hml, hmh, -, -⟩ := h
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hg : (9017 / 1000 : ℝ) ≤ (m - 1) * (203 / 10) - 1 := by linarith
  refine ⟨?_, by linarith, by linarith, ?_⟩
  · nlinarith [mul_le_mul ht1 ht1 ht0 (by norm_num : (0 : ℝ) ≤ 1)]
  · nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 9017 / 1000) hg]

/-! ### The trap: the finite closure, checked by the kernel -/

set_option maxHeartbeats 1000000 in
/-- The 146 states of the closure (every one is a non-returning state; none is one of the nine). -/
def trap : List St := [
    (-2, -2, 1, 0), (-2, -1, -1, 1), (-2, -1, 0, 0), (-2, -1, 0, 1), (-2, -1, 1, 0), (-2, 0, 0, 0),
    (-2, 0, 1, -1), (-2, 0, 1, 0), (-2, 0, 1, 1), (-1, -3, 1, 0), (-1, -2, -1, 1), (-1, -2, 1, 0),
    (-1, -2, 2, -1), (-1, -1, -1, 1), (-1, -1, 0, 0), (-1, -1, 0, 1), (-1, -1, 1, -1), (-1, -1, 1, 0),
    (-1, -1, 1, 1), (-1, -1, 2, -2), (-1, -1, 2, -1), (-1, -1, 2, 0), (-1, 0, -2, 1), (-1, 0, -2, 2),
    (-1, 0, -1, 0), (-1, 0, -1, 1), (-1, 0, -1, 2), (-1, 0, 0, -1), (-1, 0, 0, 1), (-1, 0, 0, 2),
    (-1, 0, 1, -1), (-1, 0, 1, 0), (-1, 0, 1, 1), (-1, 0, 2, -1), (-1, 0, 2, 0), (-1, 1, -2, 0),
    (-1, 1, -1, 2), (-1, 1, 0, -1), (-1, 1, 0, 1), (-1, 1, 1, -1), (-1, 1, 1, 0), (-1, 2, 0, -1),
    (-1, 2, 0, 0), (-1, 2, 1, 0), (0, -3, 1, 0), (0, -2, 0, 0), (0, -2, 0, 1), (0, -2, 1, -1),
    (0, -2, 1, 0), (0, -2, 1, 1), (0, -2, 2, -1), (0, -2, 2, 0), (0, -2, 3, -1), (0, -1, -2, 1),
    (0, -1, -1, 0), (0, -1, -1, 1), (0, -1, 0, -1), (0, -1, 0, 0), (0, -1, 0, 1), (0, -1, 1, -1),
    (0, -1, 1, 0), (0, -1, 1, 1), (0, -1, 2, -2), (0, -1, 2, -1), (0, -1, 2, 0), (0, -1, 3, -1),
    (0, 0, -2, 0), (0, 0, -2, 1), (0, 0, -2, 2), (0, 0, -1, 0), (0, 0, -1, 1), (0, 0, -1, 2),
    (0, 0, 0, -1), (0, 0, 0, 1), (0, 0, 1, -2), (0, 0, 1, -1), (0, 0, 1, 0), (0, 0, 2, -2),
    (0, 0, 2, -1), (0, 0, 2, 0), (0, 1, -3, 1), (0, 1, -2, 0), (0, 1, -2, 1), (0, 1, -2, 2),
    (0, 1, -1, -1), (0, 1, -1, 0), (0, 1, -1, 1), (0, 1, 0, -1), (0, 1, 0, 0), (0, 1, 0, 1),
    (0, 1, 1, -1), (0, 1, 1, 0), (0, 1, 2, -1), (0, 2, -3, 1), (0, 2, -2, 0), (0, 2, -2, 1),
    (0, 2, -1, -1), (0, 2, -1, 0), (0, 2, -1, 1), (0, 2, 0, -1), (0, 2, 0, 0), (0, 3, -1, 0),
    (1, -2, -1, 0), (1, -2, 0, 0), (1, -2, 0, 1), (1, -1, -1, 0), (1, -1, -1, 1), (1, -1, 0, -1),
    (1, -1, 0, 1), (1, -1, 1, -2), (1, -1, 2, 0), (1, 0, -2, 0), (1, 0, -2, 1), (1, 0, -1, -1),
    (1, 0, -1, 0), (1, 0, -1, 1), (1, 0, 0, -2), (1, 0, 0, -1), (1, 0, 0, 1), (1, 0, 1, -2),
    (1, 0, 1, -1), (1, 0, 1, 0), (1, 0, 2, -2), (1, 0, 2, -1), (1, 1, -2, 0), (1, 1, -2, 1),
    (1, 1, -2, 2), (1, 1, -1, -1), (1, 1, -1, 0), (1, 1, -1, 1), (1, 1, 0, -1), (1, 1, 0, 0),
    (1, 1, 1, -1), (1, 2, -2, 1), (1, 2, -1, 0), (1, 2, 1, -1), (1, 3, -1, 0), (2, 0, -1, -1),
    (2, 0, -1, 0), (2, 0, -1, 1), (2, 0, 0, 0), (2, 1, -1, 0), (2, 1, 0, -1), (2, 1, 0, 0),
    (2, 1, 1, -1), (2, 2, -1, 0)]

/-- A successor is accounted for: it is in the trap, or one of the two integer checks kills it. -/
def okSucc (s : St) : Bool := decide (s ∈ trap) || checkR s || checkP s

/-- The closure check: 146 states, three successors each. -/
theorem trap_closed :
    (trap.all fun s => okSucc (step s 0) && okSucc (step s 1) && okSucc (step s (-1))) = true := by
  decide +kernel

theorem zero_not_mem_trap : (0 : St) ∉ trap := by decide +kernel

/-- Successors of the nine: each is one of the nine or lies in the trap. -/
def bOK (s : St) : Bool := decide (∃ j : Fin 9, s = st9 j) || decide (s ∈ trap)

theorem boundary_closed :
    ((List.finRange 9).all fun i =>
      bOK (step (st9 i) 0) && bOK (step (st9 i) 1) && bOK (step (st9 i) (-1))) = true := by
  decide +kernel

/-! ### Dead states never return -/

/-- A state certified never to return: it is in the trap, or its real embedding is too large, or its
norm form at the complex pair is too large. -/
def Dead (β t m : ℝ) (s : St) : Prop :=
  s ∈ trap ∨ 1 < (β - 1) * |evR β s| ∨ (203 / 10 : ℝ) < Npair t m s

theorem okSucc_sound {β t m : ℝ} (hR : RootR β) (hP : RootP t m) {s : St}
    (h : okSucc s = true) : Dead β t m s := by
  unfold okSucc at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (checkR_sound hR.1 hR.2.1 s h))
  · exact Or.inr (Or.inr (checkP_sound hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 s h))

/-- `Dead` is closed under every step. -/
theorem dead_step {β t m : ℝ} (hR : RootR β) (hP : RootP t m) {s : St} (hs : Dead β t m s)
    {d : ℤ} (hd : d = 0 ∨ d = 1 ∨ d = -1) : Dead β t m (step s d) := by
  rcases hs with hs | hs | hs
  · have h := List.all_eq_true.mp trap_closed s hs
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    rcases hd with rfl | rfl | rfl
    · exact okSucc_sound hR hP h0
    · exact okSucc_sound hR hP h1
    · exact okSucc_sound hR hP h2
  · have hβ1 : (1 : ℝ) < β := by linarith [hR.1]
    exact Or.inr (Or.inl (real_route β hβ1 hR.2.2 s d hd hs))
  · obtain ⟨hdisc, hm, hK1, hK2⟩ := rootP_facts hP
    exact Or.inr (Or.inr
      (Npair_step t m _ hP.2.2.2.2.1 hP.2.2.2.2.2 hdisc hK1 hK2 hm s d hd hs))

theorem dead_ne_zero {β t m : ℝ} {s : St} (hs : Dead β t m s) : s ≠ 0 := by
  rintro rfl
  rcases hs with hs | hs | hs
  · exact zero_not_mem_trap hs
  · norm_num [evR] at hs
  · norm_num [Npair, Nf, prA, prB] at hs

/-- A dead state has no walk to `0`, of any length, in the full graph. -/
theorem fullWalks_dead {β t m : ℝ} (hR : RootR β) (hP : RootP t m) (n : ℕ) :
    ∀ s : St, Dead β t m s → fullWalks n s = 0 := by
  induction n with
  | zero =>
    intro s hs
    rw [fullWalks_zero]
    simp [dead_ne_zero hs]
  | succ n ih =>
    intro s hs
    have h0 := ih _ (dead_step hR hP hs (Or.inl rfl))
    have h1 := ih _ (dead_step hR hP hs (Or.inr (Or.inl rfl)))
    have h2 := ih _ (dead_step hR hP hs (Or.inr (Or.inr rfl)))
    simp [fullWalks_succ, h0, h1, h2]

/-- Every trap state never returns: no walk to `0` of any length. -/
theorem trap_never_returns (s : St) (hs : s ∈ trap) (n : ℕ) : fullWalks n s = 0 := by
  obtain ⟨β, hR⟩ := exists_rootR
  obtain ⟨t, m, hP⟩ := exists_rootP
  exact fullWalks_dead hR hP n s (Or.inl hs)

/-- Part (b).  A successor of one of the nine states is one of the nine, or it never returns to `0`
(the weighted number of walks from it to `0` is `0` for every length; weights are positive, so this
says there is no walk). -/
theorem boundary_never_returns (i : Fin 9) (d : ℤ) (hd : d = 0 ∨ d = 1 ∨ d = -1) :
    (∃ j : Fin 9, step (st9 i) d = st9 j) ∨ ∀ n : ℕ, fullWalks n (step (st9 i) d) = 0 := by
  have h := List.all_eq_true.mp boundary_closed i (List.mem_finRange i)
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have key : ∀ s : St, bOK s = true → (∃ j : Fin 9, s = st9 j) ∨ ∀ n : ℕ, fullWalks n s = 0 := by
    intro s hs
    unfold bOK at hs
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hs
    rcases hs with hs | hs
    · exact Or.inl hs
    · exact Or.inr (trap_never_returns s hs)
  rcases hd with rfl | rfl | rfl
  · exact key _ h0
  · exact key _ h1
  · exact key _ h2

/-- Part (b), in the brief's words: a state outside the nine that is a successor of one of the nine
can never reach `0`. -/
theorem boundary_never_returns' (i : Fin 9) (d : ℤ) (hd : d = 0 ∨ d = 1 ∨ d = -1)
    (hout : ∀ j : Fin 9, step (st9 i) d ≠ st9 j) (n : ℕ) : fullWalks n (step (st9 i) d) = 0 :=
  (boundary_never_returns i d hd).resolve_left (fun ⟨j, hj⟩ => hout j hj) n

/-- The boundary is not empty and not trivial: fourteen successors of the nine lie outside the
nine (control for the statement above). -/
theorem boundary_count :
    ((List.finRange 9).map fun i =>
      ([0, 1, -1].filter fun d : ℤ => !decide (∃ j : Fin 9, step (st9 i) d = st9 j)).length).sum
      = 14 := by
  decide +kernel

end CoincidenceCount
