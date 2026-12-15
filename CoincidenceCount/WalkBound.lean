module
public import Mathlib

@[expose] public section
/-!
# CoincidenceCount.WalkBound

The walk bound, general; and the general part of the quartic sign test.
-/

namespace CoincidenceCount

/-- Weighted walk bound, pure natural-number form.  `A` has entries in `ℕ`, `v` is any `ℕ`-vector,
`μ = p / q` is carried as the pair `(p, q)`.  If `q · (Aᵀ v)ⱼ ≤ p · vⱼ` for all `j`, then
`qⁿ · ((Aⁿ)ᵀ v)ⱼ ≤ pⁿ · vⱼ` for all `n` and `j`. -/
theorem weighted_walk_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℕ) (v : ι → ℕ) (p q : ℕ)
    (h : ∀ j, q * ∑ i, A i j * v i ≤ p * v j) (n : ℕ) :
    ∀ j, q ^ n * ∑ i, (A ^ n) i j * v i ≤ p ^ n * v j := by
  induction n with
  | zero =>
    intro j
    simp [Matrix.one_apply]
  | succ n ih =>
    intro j
    have key : ∑ i, (A ^ (n + 1)) i j * v i = ∑ k, A k j * ∑ i, (A ^ n) i k * v i := by
      simp only [pow_succ, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    have ih' : ∀ k, A k j * (q ^ n * ∑ i, (A ^ n) i k * v i) ≤ A k j * (p ^ n * v k) :=
      fun k => Nat.mul_le_mul_left _ (ih k)
    calc q ^ (n + 1) * ∑ i, (A ^ (n + 1)) i j * v i
        = q * ∑ k, A k j * (q ^ n * ∑ i, (A ^ n) i k * v i) := by
          rw [key, pow_succ, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ ≤ q * ∑ k, A k j * (p ^ n * v k) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun k _ => ih' k)
      _ = p ^ n * (q * ∑ k, A k j * v k) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ ≤ p ^ n * (p * v j) := Nat.mul_le_mul_left _ (h j)
      _ = p ^ (n + 1) * v j := by ring

/-- Diagonal walk bound, pure natural-number form: `qⁿ · (Aⁿ)ᵢᵢ ≤ pⁿ` for every `n` and `i`
(so also for `n = 0`), when `v` is entrywise positive. -/
theorem diag_walk_bound_nat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℕ) (v : ι → ℕ) (hv : ∀ i, 0 < v i) (p q : ℕ)
    (h : ∀ j, q * ∑ i, A i j * v i ≤ p * v j) (n : ℕ) (i : ι) :
    q ^ n * (A ^ n) i i ≤ p ^ n := by
  have hw := weighted_walk_bound A v p q h n i
  have hterm : (A ^ n) i i * v i ≤ ∑ k, (A ^ n) k i * v k :=
    Finset.single_le_sum (f := fun k => (A ^ n) k i * v k) (fun k _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hmul : (q ^ n * (A ^ n) i i) * v i ≤ p ^ n * v i := by
    calc (q ^ n * (A ^ n) i i) * v i = q ^ n * ((A ^ n) i i * v i) := by ring
      _ ≤ q ^ n * ∑ k, (A ^ n) k i * v k := Nat.mul_le_mul_left _ hterm
      _ ≤ p ^ n * v i := hw
  exact Nat.le_of_mul_le_mul_right hmul (hv i)

/-- Diagonal walk bound in any linearly ordered field `K` (for instance `ℚ` or `ℝ`), with
`μ = p / q`: `(Aⁿ)ᵢᵢ ≤ (p/q)ⁿ` for every `n` and `i`. -/
theorem diag_walk_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℕ) (v : ι → ℕ) (hv : ∀ i, 0 < v i) (p q : ℕ) (hq : 0 < q)
    (h : ∀ j, q * ∑ i, A i j * v i ≤ p * v j) (n : ℕ) (i : ι) :
    (((A ^ n) i i : ℕ) : K) ≤ ((p : K) / (q : K)) ^ n := by
  have h1 := diag_walk_bound_nat A v hv p q h n i
  have hqK : (0 : K) < (q : K) := by exact_mod_cast hq
  have h2 : (((A ^ n) i i : ℕ) : K) * (q : K) ^ n ≤ (p : K) ^ n := by
    rw [mul_comm]; exact_mod_cast h1
  rw [div_pow]
  first
    | exact (le_div_iff₀ (pow_pos hqK n)).mpr h2
    | exact (le_div_iff (pow_pos hqK n)).mpr h2

/-! ### The quartic `x⁴ − x³ + x² − x − 1` in a linearly ordered field (no completeness used) -/

section Quartic
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `x ↦ x⁴ − x³ + x² − x − 1` is strictly increasing on `[1, ∞)`. -/
theorem quartic_strict_mono {x y : K} (hx : 1 ≤ x) (hxy : x < y) :
    x ^ 4 - x ^ 3 + x ^ 2 - x - 1 < y ^ 4 - y ^ 3 + y ^ 2 - y - 1 := by
  have hy : 1 ≤ y := le_trans hx (le_of_lt hxy)
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hg : 0 < (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3) - (y ^ 2 + y * x + x ^ 2) + (y + x) - 1 := by
    nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.2 hy),
      mul_nonneg (mul_nonneg hy0 hx0) (sub_nonneg.2 hy),
      mul_nonneg (sq_nonneg x) (sub_nonneg.2 hx), mul_nonneg hy0 (sq_nonneg x)]
  have hprod := mul_pos (sub_pos.2 hxy) hg
  nlinarith [hprod]

/-- A positive root of the quartic is larger than `1`. -/
theorem quartic_root_gt_one (β : K) (hβ : 0 < β) (hroot : β ^ 4 - β ^ 3 + β ^ 2 - β - 1 = 0) :
    1 < β := by
  by_contra hcon
  have hle : β ≤ 1 := not_lt.mp hcon
  nlinarith [mul_nonneg (pow_pos hβ 3).le (sub_nonneg.2 hle), mul_nonneg hβ.le (sub_nonneg.2 hle)]

/-- The sign test.  For natural numbers `p, q > 0` with `p ≤ 4q` (that is `4q/p ≥ 1`) and
`p⁴ · f(4q/p) > 0` written as an inequality of natural numbers, every positive root `β` of
`f = x⁴ − x³ + x² − x − 1` in `K` satisfies `p/q < 4/β`. -/
theorem ratio_lt_four_div_root (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ 4 * q)
    (hsign : (4 * q) ^ 3 * p + 4 * q * p ^ 3 + p ^ 4 < (4 * q) ^ 4 + (4 * q) ^ 2 * p ^ 2)
    (β : K) (hβ : 0 < β) (hroot : β ^ 4 - β ^ 3 + β ^ 2 - β - 1 = 0) :
    (p : K) / (q : K) < 4 / β := by
  have hpK : (0 : K) < (p : K) := by exact_mod_cast hp
  have hqK : (0 : K) < (q : K) := by exact_mod_cast hq
  have hp0 : (p : K) ≠ 0 := ne_of_gt hpK
  have hq0 : (q : K) ≠ 0 := ne_of_gt hqK
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  have hpqK : (p : K) ≤ 4 * (q : K) := by exact_mod_cast hpq
  have hsignK : (4 * (q : K)) ^ 3 * (p : K) + 4 * (q : K) * (p : K) ^ 3 + (p : K) ^ 4
      < (4 * (q : K)) ^ 4 + (4 * (q : K)) ^ 2 * (p : K) ^ 2 := by exact_mod_cast hsign
  have hmain : (p : K) * β < 4 * (q : K) := by
    by_contra hcon
    have hcon' : 4 * (q : K) ≤ (p : K) * β := not_lt.mp hcon
    obtain ⟨x₀, hx₀⟩ : ∃ x : K, x = 4 * (q : K) / (p : K) := ⟨_, rfl⟩
    have hx₀p : x₀ * (p : K) = 4 * (q : K) := by
      rw [hx₀]; first | exact div_mul_cancel₀ _ hp0 | field_simp
    have hx1 : 1 ≤ x₀ := by
      by_contra hlt
      have hlt' : x₀ < 1 := not_le.mp hlt
      nlinarith [mul_lt_mul_of_pos_right hlt' hpK]
    have hβx : x₀ ≤ β := by
      by_contra hlt
      have hlt' : β < x₀ := not_le.mp hlt
      nlinarith [mul_lt_mul_of_pos_right hlt' hpK]
    have hfx : 0 < x₀ ^ 4 - x₀ ^ 3 + x₀ ^ 2 - x₀ - 1 := by
      have e : (x₀ ^ 4 - x₀ ^ 3 + x₀ ^ 2 - x₀ - 1) * (p : K) ^ 4
          = (4 * (q : K)) ^ 4 + (4 * (q : K)) ^ 2 * (p : K) ^ 2
            - ((4 * (q : K)) ^ 3 * (p : K) + 4 * (q : K) * (p : K) ^ 3 + (p : K) ^ 4) := by
        rw [← hx₀p]; ring
      have hpos : 0 < (x₀ ^ 4 - x₀ ^ 3 + x₀ ^ 2 - x₀ - 1) * (p : K) ^ 4 := by
        rw [e]; linarith
      by_contra hneg
      have hneg' : x₀ ^ 4 - x₀ ^ 3 + x₀ ^ 2 - x₀ - 1 ≤ 0 := not_lt.mp hneg
      have := mul_nonneg (neg_nonneg.2 hneg') (pow_pos hpK 4).le
      linarith
    rcases eq_or_lt_of_le hβx with heq | hlt
    · rw [heq] at hfx; linarith
    · have := quartic_strict_mono hx1 hlt; linarith
  have key : (p : K) / (q : K) - 4 / β = ((p : K) * β - 4 * (q : K)) / ((q : K) * β) := by
    first | (field_simp; ring) | field_simp
  have hneg : ((p : K) * β - 4 * (q : K)) / ((q : K) * β) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (mul_pos hqK hβ)
  linarith

end Quartic

end CoincidenceCount
