module
public import CoincidenceCount.Nine

@[expose] public section
/-!
# CoincidenceCount.ZnDef

The polynomial `fPoly = X⁴ − X³ + X² − X − 1` of the 9-state row and its count `Zn`, stated directly.
`Zn = ZnOf fPoly` by `rfl` (CoincidenceCount/Gen/ZnOf.lean); `CoincidenceCount/Count.lean` carries a
written-out guard.
-/

open Polynomial

namespace CoincidenceCount

/-- `f = X⁴ − X³ + X² − X − 1` in `ℤ[X]`. -/
noncomputable def fPoly : ℤ[X] := X ^ 4 - X ^ 3 + X ^ 2 - X - 1

/-- `Zₙ(f)`: the number of pairs `(i, j)` of 0/1 words of length `n` with `f ∣ Σₖ (iₖ − jₖ) Xᵏ`. -/
noncomputable def Zn (n : ℕ) : ℕ :=
  Nat.card {w : (Fin n → Fin 2) × (Fin n → Fin 2) //
    fPoly ∣ ∑ k : Fin n, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)}

end CoincidenceCount
