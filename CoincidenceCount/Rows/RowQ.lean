module
public import CoincidenceCount.Rows.RowQCheck
public import CoincidenceCount.Gen.Small

@[expose] public section
/-!
# CoincidenceCount.Rows.RowQ

THE ROW f = X ^ 4 - X - 1 (coefficient tuple c = (c₀, c₁, c₂, c₃) = (-1, -1, 0, 0)): the assembly.
  * `Zn_lt`: for every positive root `β` of `f` in a linearly ordered field and every `n ≥ 1`,
    `Zₙ(f) < (4/β)ⁿ`, with `ZnOf` exactly as defined in CoincidenceCount/Gen/ZnOf.lean.
  * `Zn_le`, `Zn_le_written_out`: `qⁿ · Zₙ(f) ≤ pⁿ` with `p/q` the μ of the author's certificate (two 173-digit integers).
  * `mu_margin`: `μ + 0.378712 < 4/β` (the margin of the author's certificate).
  * `pos_root_unique`, `exists_pos_root`, `pos_real_root_bracket`: "every positive root" names one number.
  * `Zn_small`: Z₁ … Z₅ = 2, 4, 8, 16, 40 from the definition alone.
Inputs: `row_ok` (CoincidenceCount/Rows/RowQCheck.lean, one kernel evaluation of the general tree checker), `encl`
(CoincidenceCount/Rows/RowQEncl.lean, the quadratic factor of the complex pair), and the general layer CoincidenceCount/Gen/*.
Builder: raw 6121 states, trimmed 1253, 2687 edges.  Here: live 1253 (the trimmed ones), trap 4868.
The expanding conjugates are the positive real root (≈ 1.220744) and the complex pair (|z|² ≈ 1.130685);
the negative real root (≈ −0.724492) is inside the unit circle and is not used.
-/

open Polynomial

namespace CoincidenceCount.RowQ

theorem f_eq : (X ^ 4 - X - 1 : ℤ[X]) = quartic c := by
  show (X ^ 4 - X - 1 : ℤ[X]) = X ^ 4 + C (0 : ℤ) * X ^ 3 + C (0 : ℤ) * X ^ 2 + C (-1 : ℤ) * X + C (-1 : ℤ)
  simp only [map_neg, map_one, map_zero]
  ring

/-- `qⁿ · Zₙ(f) ≤ pⁿ` in `ℕ`, for every `n`; `p/q` is the μ of the author's certificate. -/
theorem Zn_le (n : ℕ) : q ^ n * ZnOf (X ^ 4 - X - 1 : ℤ[X]) n ≤ p ^ n := by
  rw [f_eq]
  exact ZnOf_le_of_rowOKPT c [tR] P trap live p q encl row_ok n

/-- THE ROW.  For every positive root `β` of `f = X ^ 4 - X - 1` in a linearly ordered field and
every `n ≥ 1`, `Zₙ(f) < (4/β)ⁿ`. -/
theorem Zn_lt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 4 - β - 1 = 0) (n : ℕ) (hn : 1 ≤ n) :
    ((ZnOf (X ^ 4 - X - 1 : ℤ[X]) n : ℕ) : K) < (4 / β) ^ n := by
  rw [f_eq]
  refine ZnOf_lt_of_rowOKPT c [tR] P trap live p q encl row_ok β hβ ?_ n hn
  show β ^ 4 + ((0 : ℤ) : K) * β ^ 3 + ((0 : ℤ) : K) * β ^ 2 + ((-1 : ℤ) : K) * β + ((-1 : ℤ) : K) = 0
  push_cast
  linear_combination hroot

/-- The same with `ZnOf` written out: the statement does not depend on where the definition lives. -/
theorem Zn_lt_unfolded {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 4 - β - 1 = 0) (n : ℕ) (hn : 1 ≤ n) :
    ((Nat.card {w : (Fin n → Fin 2) × (Fin n → Fin 2) //
      (X ^ 4 - X - 1 : ℤ[X]) ∣
        ∑ k : Fin n, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)} : ℕ) : K)
      < (4 / β) ^ n :=
  Zn_lt β hβ hroot n hn

/-! ### The constant, written out -/

/-- `Zn_le` with the constant written out: `mu_denⁿ · Zₙ(f) ≤ mu_numⁿ`, the two integers being `q` and `p`,
that is `Zₙ ≤ μⁿ` with μ ≈ 2.897977644486444. -/
theorem Zn_le_written_out (n : ℕ) :
    (12877187931034798479778507953242882595488812364819737442529203364688043367185135378595580137373170368713386489837996534541243464038141435698596333928898806560954510619859267 : ℕ) ^ n
        * ZnOf (X ^ 4 - X - 1 : ℤ[X]) n
      ≤ (37317802747989490464985930667961601081404585284960077070252491066896196132902642666237232566021607158254478631637651845739441752898598130925875222770467927837938690371051158 : ℕ) ^ n :=
  Zn_le n

theorem q_pos : 0 < q := by decide +kernel

/-- The margin of the author's certificate: `μ + 0.378712 < 4/β` for every positive root `β` of `f`
(`μ = p/q`).  By the Taylor test at the rational point `4 / (μ + 0.378712)`. -/
theorem mu_margin {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 4 - β - 1 = 0) :
    (p : K) / (q : K) + 378712 / 1000000 < 4 / β := by
  have hT : taylorOK c (4 * (q : ℤ) * 1000000) ((p : ℤ) * 1000000 + 378712 * (q : ℤ)) = true := by
    decide +kernel
  have hroot' : evq c β = 0 := by
    show β ^ 4 + ((0 : ℤ) : K) * β ^ 3 + ((0 : ℤ) : K) * β ^ 2 + ((-1 : ℤ) : K) * β
      + ((-1 : ℤ) : K) = 0
    push_cast
    linear_combination hroot
  have h := root_lt_of_taylor c _ _ hT β hroot'
  have hq : (0 : K) < (q : K) := by exact_mod_cast q_pos
  push_cast at h
  rw [div_add_div _ _ hq.ne' (by norm_num), div_lt_div_iff₀ (by positivity) hβ]
  linarith

/-! ### The hypotheses name one number -/

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A positive root of `X⁴ − X − 1` is larger than `1`. -/
theorem root_gt_one (x : K) (hx : 0 < x) (h : x ^ 4 - x - 1 = 0) : 1 < x := by
  by_contra hcon
  have hle : x ≤ 1 := not_lt.mp hcon
  have h2 : x ^ 2 ≤ 1 := by linarith [mul_nonneg (sub_nonneg.2 hle) hx.le]
  have h4 : x ^ 4 ≤ 1 := by linarith [mul_nonneg (sub_nonneg.2 h2) (sq_nonneg x)]
  linarith

/-- The positive root of `X⁴ − X − 1` is unique, in any linearly ordered field. -/
theorem pos_root_unique (x y : K) (hx : 0 < x) (hy : 0 < y)
    (fx : x ^ 4 - x - 1 = 0) (fy : y ^ 4 - y - 1 = 0) : x = y := by
  have hx1 := root_gt_one x hx fx
  have a1 : 0 < (x - 1) * x := mul_pos (sub_pos.2 hx1) hx
  have a2 : 0 < (x - 1) * x * x := mul_pos a1 hx
  have b1 : 0 < y ^ 3 := by positivity
  have b2 : 0 < y ^ 2 * x := by positivity
  have b3 : 0 < y * x ^ 2 := by positivity
  have hQ : 0 < y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3 - 1 := by linarith
  have key : (y - x) * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3 - 1) = 0 := by
    linear_combination fy - fx
  rcases mul_eq_zero.mp key with h | h
  · linarith
  · linarith

end

/-- A positive real root exists, in the stated bracket (intermediate value theorem, through
`RealTest.exists_root`). -/
theorem exists_pos_root : ∃ β : ℝ, (1220744 : ℝ) ≤ 1000000 * β ∧ 1000000 * β ≤ 1220745
    ∧ β ^ 4 - β - 1 = 0 := by
  obtain ⟨r, hr0, he⟩ := RealTest.exists_root tR c (by decide +kernel)
  have h1 : ((1220744 : ℤ) : ℝ) ≤ ((1000000 : ℤ) : ℝ) * r := he.h1l
  have h2 : ((1000000 : ℤ) : ℝ) * r ≤ ((1220745 : ℤ) : ℝ) := he.h1u
  have h3 : r ^ 4 + ((0 : ℤ) : ℝ) * r ^ 3 + ((0 : ℤ) : ℝ) * r ^ 2 + ((-1 : ℤ) : ℝ) * r
      + ((-1 : ℤ) : ℝ) = 0 := hr0
  push_cast at h1 h2 h3
  exact ⟨r, h1, h2, by linear_combination h3⟩

/-- Every positive real root of `f` lies in `[1.220744, 1.220745]`. -/
theorem pos_real_root_bracket (β : ℝ) (hβ : 0 < β) (h : β ^ 4 - β - 1 = 0) :
    (1220744 : ℝ) ≤ 1000000 * β ∧ 1000000 * β ≤ 1220745 := by
  obtain ⟨b, h1, h2, h3⟩ := exists_pos_root
  have hb : (0 : ℝ) < b := by linarith
  rw [pos_root_unique β b hβ hb h h3]
  exact ⟨h1, h2⟩

theorem Zn_lt_real_instance : ∃ β : ℝ, 0 < β ∧ β ^ 4 - β - 1 = 0 ∧
    ∀ n : ℕ, 1 ≤ n → ((ZnOf (X ^ 4 - X - 1 : ℤ[X]) n : ℕ) : ℝ) < (4 / β) ^ n := by
  obtain ⟨β, h1, -, h3⟩ := exists_pos_root
  have hβ : (0 : ℝ) < β := by linarith
  exact ⟨β, hβ, h3, fun n hn => Zn_lt β hβ h3 n hn⟩

/-! ### The definition check: the first values of `Zₙ(f)` from the definition alone -/

/-- The 1024 pairs of words of length 5, counted by the kernel. -/
theorem count_five :
    Fintype.card {w : (Fin 5 → Fin 2) × (Fin 5 → Fin 2) // ∀ j : Fin 4, rho5G c w j = 0} = 40 := by
  decide +kernel

/-- From the definition alone (CoincidenceCount/Gen/Small.lean: no graph, no certificate): `Z₁..Z₄ = 2ⁿ` (true
for every monic quartic) and `Z₅ = 40` (the first value that depends on the coefficients). -/
theorem Zn_small : ZnOf (X ^ 4 - X - 1 : ℤ[X]) 1 = 2 ∧ ZnOf (X ^ 4 - X - 1 : ℤ[X]) 2 = 4
    ∧ ZnOf (X ^ 4 - X - 1 : ℤ[X]) 3 = 8 ∧ ZnOf (X ^ 4 - X - 1 : ℤ[X]) 4 = 16
    ∧ ZnOf (X ^ 4 - X - 1 : ℤ[X]) 5 = 40 := by
  rw [f_eq]
  refine ⟨ZnOf_quartic_of_le_four c 1 (by norm_num), ZnOf_quartic_of_le_four c 2 (by norm_num),
    ZnOf_quartic_of_le_four c 3 (by norm_num), ZnOf_quartic_of_le_four c 4 (by norm_num), ?_⟩
  rw [ZnOf_quartic_five]
  exact count_five

/-! ### Controls (cheap ones; the heavy check is `row_ok`) -/

/-- The full-graph recursion itself, evaluated by the kernel (3ⁿ branches; no trap, no weights). -/
theorem fullWalks_spot : fullWalksG c 1 0 = 2 ∧ fullWalksG c 2 0 = 4 ∧ fullWalksG c 3 0 = 8
    ∧ fullWalksG c 4 0 = 16 ∧ fullWalksG c 5 0 = 40 ∧ fullWalksG c 6 0 = 104 ∧ fullWalksG c 7 0 = 272
    ∧ fullWalksG c 8 0 = 736 := by
  decide +kernel

/-- `Zₙ(f)` for `n = 6, 7, 8`, through the count `ZnOf_quartic_eq_fullWalksG` (general layer) and the
recursion evaluated by the kernel.  (Unlike `Zn_small` this uses the graph layer.) -/
theorem Zn_six_to_eight : ZnOf (X ^ 4 - X - 1 : ℤ[X]) 6 = 104 ∧ ZnOf (X ^ 4 - X - 1 : ℤ[X]) 7 = 272
    ∧ ZnOf (X ^ 4 - X - 1 : ℤ[X]) 8 = 736 := by
  rw [f_eq]
  simp only [ZnOf_quartic_eq_fullWalksG]
  exact ⟨fullWalks_spot.2.2.2.2.2.1, fullWalks_spot.2.2.2.2.2.2.1, fullWalks_spot.2.2.2.2.2.2.2⟩

/-- Control: no live state is in the trap and none is killed by an integer test. -/
theorem live_not_dead :
    (live.all fun s => !trap.has s && !chkRP [tR] P s) = true := by decide +kernel

/-- Control: without the trap the certificate is REJECTED (the closure is really used). -/
theorem cert_fails_without_trap :
    certOKT c (chkRP [tR] P) STree.leaf live p q = false := by decide +kernel

/-- Control: without the archimedean tests the certificate is REJECTED. -/
theorem cert_fails_without_tests : certOKT c (fun _ => false) trap live p q = false := by
  decide +kernel

/-- Control: with the real test alone the certificate is REJECTED, and with the pair test alone it is
REJECTED: both expanding places are needed for this certificate. -/
theorem cert_fails_with_one_test : certOKT c (chkReal [tR]) trap live p q = false
    ∧ certOKT c (fun s => P.check s) trap live p q = false := by
  decide +kernel

end CoincidenceCount.RowQ
