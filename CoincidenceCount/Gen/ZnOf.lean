module
public import CoincidenceCount.ZnDef
public import CoincidenceCount.Defs

@[expose] public section
/-!
# CoincidenceCount.Gen.ZnOf

`ZnOf f n` is defined in CoincidenceCount/Defs.lean (the block that `Challenge.lean` carries).  It is the
definition of `Zn` (CoincidenceCount/ZnDef.lean) with the polynomial as a parameter, the SAME body;
`Zn = ZnOf fPoly` by `rfl`.  `quartic c`: the monic quartic `X⁴ + c₃X³ + c₂X² + c₁X + c₀` for the coefficient
tuple `c = (c₀, c₁, c₂, c₃)`; `fPoly = quartic (-1, -1, 1, -1)`.
This module states no graph, no step function and no inequality.
-/

open Polynomial

namespace CoincidenceCount

/-! ## `ZnOf` (defined in CoincidenceCount/Defs.lean) and monic quartics -/

theorem Zn_eq_ZnOf : Zn = ZnOf fPoly := rfl

noncomputable def quartic (c : ℤ × ℤ × ℤ × ℤ) : ℤ[X] :=
  X ^ 4 + C c.2.2.2 * X ^ 3 + C c.2.2.1 * X ^ 2 + C c.2.1 * X + C c.1

theorem quartic_monic (c : ℤ × ℤ × ℤ × ℤ) : (quartic c).Monic := by
  unfold quartic
  monicity!

theorem quartic_natDegree (c : ℤ × ℤ × ℤ × ℤ) : (quartic c).natDegree = 4 := by
  unfold quartic
  compute_degree!

theorem fPoly_eq_quartic : fPoly = quartic (-1, -1, 1, -1) := by
  show (X ^ 4 - X ^ 3 + X ^ 2 - X - 1 : ℤ[X])
    = X ^ 4 + C (-1 : ℤ) * X ^ 3 + C (1 : ℤ) * X ^ 2 + C (-1 : ℤ) * X + C (-1 : ℤ)
  simp only [map_neg, map_one]
  ring

end CoincidenceCount
