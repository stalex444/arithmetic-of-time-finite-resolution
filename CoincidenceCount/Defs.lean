module
public import Mathlib

@[expose] public section
/-!
# CoincidenceCount.Defs

The one definition of this entry, `ZnOf`. This module imports Mathlib only. `Challenge.lean` carries the
block between the lines `-- BEGIN DEFINITION` and `-- END DEFINITION` with the same text (BUILD.txt records
the comparison), and every proof module builds on this file.
-/

open Polynomial

namespace CoincidenceCount

-- BEGIN DEFINITION
/-- `ZnOf f n`, written `Zₙ(f)`: the number of pairs `(i, j)` of words of length `n` in the letters `0`, `1`
such that `f` divides the difference polynomial `∑ₖ (iₖ − jₖ) Xᵏ` in `ℤ[X]` (`k = 0, …, n − 1`). The type of
pairs is finite, so `Nat.card` is its number of elements. `Zₙ(f) ≥ 2ⁿ` (the pairs with `i = j`) and
`Z₀(f) = 1`. -/
noncomputable def ZnOf (f : ℤ[X]) (n : ℕ) : ℕ :=
  Nat.card {w : (Fin n → Fin 2) × (Fin n → Fin 2) //
    f ∣ ∑ k : Fin n, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)}
-- END DEFINITION

end CoincidenceCount
