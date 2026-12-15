module
public import Resolution.Pair
public import Resolution.Clock
public import Resolution.Four
public import Resolution.Eventual
public import Resolution.S1
public import Resolution.S2
public import Resolution.S3
public import Resolution.S4
public import Resolution.S5

@[expose] public section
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
  exact ⟨S1.resolves, S2.resolves, S3.resolves, S4.resolves, S5.resolves, S6.resolves, fade1, fade9, fade3, fadeQ, fade2⟩

/-- Every exact coincidence is carried across by one word bijection.
The observed agreement probabilities separate even for independent grid offsets. -/
theorem quartic_pair (x s : ℝ) (hx : 0 < x) (fx : x^4-x-1=0)
    (hs : 0 < s) (fs : s^4-s^3-1=0) :
    (∀ n : ℕ, ∃ e : Word n ≃ Word n, ∀ u v : Word n,
      value x u = value x v ↔ value s (e u) = value s (e v)) ∧
    (∀ n : ℕ, exactP x n = exactP s n) ∧
    (∀ n m : ℕ, 0 < n → 81 ≤ m → ∀ t t' : ℝ,
      seenP s n m t' / seenP x n m t ≤ 7*m*(885/1000:ℝ)^n) := by
  exact ⟨fun n => ⟨turn n,turn_iff x s hx fx hs fs⟩, match_count x s hx fx hs fs,
    pair_bound x s hx fx hs fs⟩

end Resolution
