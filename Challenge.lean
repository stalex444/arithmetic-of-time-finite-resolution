module
public import Mathlib
@[expose] public section
noncomputable section
namespace Resolution

/-- A binary word with positions 0 through n−1. -/
abbrev Word (n : ℕ) := Fin n → Fin 2

/-- The digit sum in units of the natural width β⁻ⁿ, least significant digit first.
    Dividing by βⁿ gives the usual reversed sum with powers 0 through 1−n. -/
def value {n : ℕ} (β : ℝ) (u : Word n) : ℝ :=
  β * ∑ i : Fin n, (u i).val * β ^ i.val

/-- A half-open cell of width 1/m in scaled units. t is measured in cell widths. -/
def label {n : ℕ} (β : ℝ) (m : ℕ) (t : ℝ) (u : Word n) : ℤ :=
  ⌊(m : ℝ) * value β u - t⌋

/-- Probability of an exact value match for two independent uniform binary words. -/
def exactP (β : ℝ) (n : ℕ) : ℝ :=
  (Nat.card {e : Word n × Word n // value β e.1 = value β e.2} : ℝ) / 4^n

/-- Probability of agreement of the two observed cell labels at a common offset. -/
def seenP (β : ℝ) (n m : ℕ) (t : ℝ) : ℝ :=
  (Nat.card {e : Word n × Word n // label β m t e.1 = label β m t e.2} : ℝ) / 4^n

/-- The binary expected squared score at success probability u with derivative v. -/
def info (u v : ℝ) : ℝ := u * (v/u)^2 + (1-u) * (-v/(1-u))^2

/-- Fisher fraction for varying the exact-match mixture weight at p.
    A false positive has conditional probability (q−p)/(1−p), held fixed. -/
def retained (p q : ℝ) : ℝ := info q (1 - (q-p)/(1-p)) / info p 1

/-- At all lengths and all offsets, at most K-fold inflation, with perfect
    discrimination at every refinement m ≥ K. The last clause witnesses
    sharpness at K−1 when K > 1. -/
def Resolves (β : ℝ) (K : ℕ) : Prop :=
  (∀ n m : ℕ, 0 < n → 0 < m → ∀ t : ℝ,
    let p := exactP β n
    let q := seenP β n m t
    0 < p ∧ p ≤ q ∧ q ≤ 1/2 ∧ q ≤ K * p ∧
    1 / (2 * (K : ℝ) - 1) ≤ retained p q ∧
    (K ≤ m → ∀ u v : Word n, label β m t u = label β m t v ↔ value β u = value β v)) ∧
  (1 < K → ∃ n : ℕ, ∃ u v : Word n, 0 < value β u - value β v ∧
    (K - 1 : ℝ) * (value β u - value β v) < 1)

/-- The exact share among apparent matches and the binary score ratio
    are bounded uniformly in the offset, with a linear cost for refinement. -/
def Fades (β r : ℝ) : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → ∀ t : ℝ,
    let p := exactP β n
    let q := seenP β n m t
    0 < p ∧ p ≤ q ∧ q ≤ 1/2 ∧ p/q ≤ 7*m*r^n ∧ retained p q ≤ 7*m*r^n

end Resolution

namespace Resolution

/-- Eleven rows of AFKP Table 1, grouped by the observed coincidence bounds. -/
theorem eleven_bases :
    (∀ x : ℝ, 0 < x → x ^ 2 - x - 1 = 0 → Resolves x 1) ∧
    (∀ x : ℝ, 0 < x → x ^ 3 - x ^ 2 - x - 1 = 0 → Resolves x 1) ∧
    (∀ x : ℝ, 0 < x → x ^ 4 - x ^ 3 - x ^ 2 - x - 1 = 0 → Resolves x 1) ∧
    (∀ x : ℝ, 0 < x → x ^ 3 - x ^ 2 - 1 = 0 → Resolves x 5) ∧
    (∀ x : ℝ, 0 < x → x ^ 3 - x - 1 = 0 → Resolves x 13) ∧
    (∀ x : ℝ, 0 < x → x ^ 4 - x ^ 3 - 1 = 0 → Resolves x 81) ∧
    (∀ x : ℝ, 0 < x → x ^ 4 - x ^ 3 - x ^ 2 + x - 1 = 0 → Fades x (853/1000)) ∧
    (∀ x : ℝ, 0 < x → x ^ 4 - x ^ 3 + x ^ 2 - x - 1 = 0 → Fades x (682/1000)) ∧
    (∀ x : ℝ, 0 < x → x ^ 4 - x ^ 2 - 1 = 0 → Fades x (790/1000)) ∧
    (∀ x : ℝ, 0 < x → x ^ 4 - x - 1 = 0 → Fades x (885/1000)) ∧
    (∀ x : ℝ, 0 < x → x ^ 4 + x ^ 3 - x ^ 2 - x - 1 = 0 → Fades x (664/1000)) := by
  sorry

/-- Every exact coincidence is carried across by one word bijection.
The observed agreement probabilities separate even for independent grid offsets. -/
theorem quartic_pair (x s : ℝ) (hx : 0 < x) (fx : x^4-x-1=0)
    (hs : 0 < s) (fs : s^4-s^3-1=0) :
    (∀ n : ℕ, ∃ e : Word n ≃ Word n, ∀ u v : Word n,
      value x u = value x v ↔ value s (e u) = value s (e v)) ∧
    (∀ n : ℕ, exactP x n = exactP s n) ∧
    (∀ n m : ℕ, 0 < n → 81 ≤ m → ∀ t t' : ℝ,
      seenP s n m t' / seenP x n m t ≤ 7*m*(885/1000:ℝ)^n) := by
  sorry

theorem threshold {x : ℝ} {K : ℕ} (h : Resolves x K) (m : ℕ) (hm : 0 < m) :
    (∀ n : ℕ, 0 < n → ∀ (t : ℝ) (u v : Word n),
      label x m t u = label x m t v ↔ value x u = value x v) ↔ K ≤ m := by
  sorry

theorem eventually_false {β r : ℝ} (h : Fades β r) (h0 : 0 ≤ r) (h1 : r < 1)
    (m : ℕ) (hm : 0 < m) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ, ∃ u v : Word n,
      label β m t u = label β m t v ∧ value β u ≠ value β v := by
  sorry

/-- A sharp gap at every length from seventeen onwards. -/
theorem cubic_exact_gap (x : ℝ) (hx : 0 < x) (hf : x^3-x-1=0) :
    (∀ n : ℕ, ∀ u v : Word n, value x v < value x u →
        1 ≤ (value x u - value x v)*x^9) ∧
    (∀ n : ℕ, 17 ≤ n → ∃ u v : Word n, (value x u - value x v)*x^9 = 1) := by
  sorry

end Resolution
