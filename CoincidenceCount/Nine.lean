module
public import CoincidenceCount.WalkBound

@[expose] public section
/-!
# CoincidenceCount.Nine

The certificate, the sign test, the walk bound and controls for the 9-state trimmed coincidence graph of f = x⁴ − x³ + x² − x − 1.
Data computed by the author's coincidence-graph builder (a script outside this repository), exact integers;
the script is not trusted: the kernel re-checks what is used.
-/

namespace CoincidenceCount

/-- Edge-weight matrix of the 9-state trimmed graph: `A9 i j` = weight of the edge `i → j`
(weight 2 for digit difference 0, weight 1 for ±1).  State `0` is the zero state.  13 nonzero entries. -/
def A9 : Matrix (Fin 9) (Fin 9) ℕ :=
  !![2, 1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     1, 0, 2, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1;
     1, 2, 0, 0, 0, 0, 0, 0, 0]

/-- The witness vector `v = (Aᵀ)¹² 𝟙 / gcd`. -/
def v9 : Fin 9 → ℕ := ![4616, 2430, 2430, 1151, 545, 258, 1151, 545, 258]

/-- The witness is entrywise positive. -/
theorem v9_pos : ∀ i : Fin 9, 0 < v9 i := by decide +kernel

/-- The certificate: `Aᵀ v ≤ μ v` entrywise with `μ = 545/258`, cleared of denominators. -/
theorem cert9 : ∀ j : Fin 9, 258 * ∑ i, A9 i j * v9 i ≤ 545 * v9 j := by decide +kernel

/-- Control (lower witness): `θ v ≤ Aᵀ v` entrywise with `θ = 2430/1151`. -/
theorem cert9_lower : ∀ j : Fin 9, 2430 * v9 j ≤ 1151 * ∑ i, A9 i j * v9 i := by decide +kernel

/-- Control (not vacuous): with `μ` replaced by the smaller rational `2430/1151` the
inequality `Aᵀ v ≤ μ v` is FALSE for this `A` and `v`. -/
theorem cert9_fails_below : ¬ ∀ j : Fin 9, 1151 * ∑ i, A9 i j * v9 i ≤ 2430 * v9 j := by
  decide +kernel

/-- Control (tight): the bound `μ = 545/258` is attained at some coordinate. -/
theorem cert9_tight : ∃ j : Fin 9, 258 * ∑ i, A9 i j * v9 i = 545 * v9 j := by decide +kernel

/-- The sign test as an inequality of natural numbers: `p⁴ f(4q/p) > 0` for `p/q = 545/258`. -/
theorem sign9 : (4 * 258) ^ 3 * 545 + 4 * 258 * 545 ^ 3 + 545 ^ 4
    < (4 * 258) ^ 4 + (4 * 258) ^ 2 * 545 ^ 2 := by norm_num

/-- For every positive root `β` of `x⁴ − x³ + x² − x − 1` in any linearly ordered field
(in particular `ℝ`), `μ = 545/258 < 4/β`.  No completeness, no existence of `β`, is used. -/
theorem mu9_lt_four_div_root {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 4 - β ^ 3 + β ^ 2 - β - 1 = 0) :
    (545 : K) / 258 < 4 / β := by
  have h := ratio_lt_four_div_root (K := K) 545 258 (by norm_num) (by norm_num) (by norm_num)
    sign9 β hβ hroot
  push_cast at h
  exact h

/-- Step 4a: `(A9ⁿ)ᵢᵢ ≤ (545/258)ⁿ` in `ℚ`, for every `n` and every state `i`. -/
theorem walk9_le_mu (n : ℕ) (i : Fin 9) : (((A9 ^ n) i i : ℕ) : ℚ) ≤ ((545 : ℚ) / 258) ^ n := by
  have h := diag_walk_bound (K := ℚ) A9 v9 v9_pos 545 258 (by norm_num) cert9 n i
  push_cast at h
  exact h

/-- Denominator-free: `258ⁿ · (A9ⁿ)ᵢᵢ ≤ 545ⁿ` in `ℕ`. -/
theorem walk9_le_mu_nat (n : ℕ) (i : Fin 9) : 258 ^ n * (A9 ^ n) i i ≤ 545 ^ n :=
  diag_walk_bound_nat A9 v9 v9_pos 545 258 cert9 n i

/-- The corollary for this row: for every positive root `β` of `x⁴ − x³ + x² − x − 1`
in a linearly ordered field `K` and every `n ≥ 1`, `(A9ⁿ)₀₀ < (4/β)ⁿ`. -/
theorem walk9_lt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 4 - β ^ 3 + β ^ 2 - β - 1 = 0) (n : ℕ) (hn : 1 ≤ n) :
    (((A9 ^ n) 0 0 : ℕ) : K) < (4 / β) ^ n := by
  have h1 : (((A9 ^ n) 0 0 : ℕ) : K) ≤ ((545 : K) / 258) ^ n := by
    have h := diag_walk_bound (K := K) A9 v9 v9_pos 545 258 (by norm_num) cert9 n 0
    push_cast at h
    exact h
  have hlt := mu9_lt_four_div_root β hβ hroot
  have h0 : (0 : K) ≤ 545 / 258 := by positivity
  have hn0 : n ≠ 0 := by omega
  have h2 : ((545 : K) / 258) ^ n < (4 / β) ^ n := by
    first
      | exact pow_lt_pow_left₀ hlt h0 hn0
      | exact pow_lt_pow_left hlt h0 hn0
      | gcongr
  exact lt_of_le_of_lt h1 h2

/-- The corollary over `ℝ`. -/
theorem walk9_lt_real (β : ℝ) (hβ : 0 < β) (hroot : β ^ 4 - β ^ 3 + β ^ 2 - β - 1 = 0)
    (n : ℕ) (hn : 1 ≤ n) : (((A9 ^ n) 0 0 : ℕ) : ℝ) < (4 / β) ^ n :=
  walk9_lt β hβ hroot n hn

end CoincidenceCount
