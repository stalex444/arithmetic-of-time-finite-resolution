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
