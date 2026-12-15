module
public import CoincidenceCount.Nine

@[expose] public section
/-!
# CoincidenceCount.Audit

`A9` IS the weighted graph that the transfer
recursion `h ↦ x·h + d` on `ℤ[x]/(f)` induces on the nine listed states.  What this file does NOT
prove: that no other state lies on a closed walk through `0` (the pruning lemma plus the
enumeration from 155 raw states), nor the bijection between pairs of words and weighted walks.
-/

open Polynomial

namespace CoincidenceCount

/-- A state: the coordinates `(h₀, h₁, h₂, h₃)` of `h₀ + h₁x + h₂x² + h₃x³` in `ℤ[x]/(f)`. -/
abbrev St := ℤ × ℤ × ℤ × ℤ

/-- Multiplication by `x` modulo `f = x⁴ − x³ + x² − x − 1`, in power-basis coordinates. -/
def stepX (h : St) : St := (h.2.2.2, h.1 + h.2.2.2, h.2.1 - h.2.2.2, h.2.2.1 + h.2.2.2)

/-- One step of the transfer recursion: `h ↦ x·h + d`. -/
def step (h : St) (d : ℤ) : St :=
  ((stepX h).1 + d, (stepX h).2.1, (stepX h).2.2.1, (stepX h).2.2.2)

/-- The polynomial of degree `< 4` with the given coordinates. -/
noncomputable def toPoly (h : St) : ℤ[X] :=
  C h.1 + C h.2.1 * X + C h.2.2.1 * X ^ 2 + C h.2.2.2 * X ^ 3

/-- `step` is `h ↦ X·h + d` modulo `f`: the difference is an explicit multiple of `f`. -/
theorem step_spec (h : St) (d : ℤ) :
    X * toPoly h + C d
      = toPoly (step h d) + C h.2.2.2 * (X ^ 4 - X ^ 3 + X ^ 2 - X - 1) := by
  first
    | (simp only [toPoly, step, stepX, map_add, map_sub]; ring)
    | (simp [toPoly, step, stepX]; ring)

/-- The nine trimmed states, in the builder's order (state `0` is zero). -/
def st9 : Fin 9 → St :=
  ![(0, 0, 0, 0), (-1, 0, 0, 0), (1, 0, 0, 0), (-1, 1, 0, 0), (1, -1, 1, 0), (-1, 1, -1, 1),
    (1, -1, 0, 0), (-1, 1, -1, 0), (1, -1, 1, -1)]

/-- The nine states are distinct. -/
theorem st9_injective : Function.Injective st9 := by decide +kernel

/-- Weight of the recursion from state `h` to state `h'`: 2 if the digit difference `0` leads there,
plus 1 for each of the digit differences `+1`, `−1` that leads there. -/
def inducedWeight (h h' : St) : ℕ :=
  (if step h 0 = h' then 2 else 0) + (if step h 1 = h' then 1 else 0)
    + (if step h (-1) = h' then 1 else 0)

/-- `A9` is exactly the weighted graph induced by the recursion on the nine listed states. -/
theorem A9_is_induced : ∀ i : Fin 9, ∀ j : Fin 9, A9 i j = inducedWeight (st9 i) (st9 j) := by
  first
    | decide +kernel
    | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel)
    | (intro i j; fin_cases i <;> fin_cases j <;> rfl)

end CoincidenceCount
