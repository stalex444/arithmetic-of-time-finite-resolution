module
public import CoincidenceCount.Gen.Real
public import CoincidenceCount.Gen.Small

@[expose] public section
/-!
# CoincidenceCount.Rows.Row3

Generated (row 3) by a script from the author's coincidence-graph builder (neither is in this repository) for the
general layer CoincidenceCount/Gen/*.  The script is not trusted: the kernel re-checks everything (`row_ok`).

f = X ^ 4 - X ^ 2 - 1   (coefficient tuple c = (c₀, c₁, c₂, c₃) = (-1, 0, -1, 0)).
Builder: raw 97 states, trimmed 25, 45 edges.  Here: live 25 states (the trimmed ones, with weights),
boundary 30 (state, digit) pairs / 30 distinct states (4 killed directly by the integer tests),
trap (closure) 72 states.  Both expanding conjugates are REAL (one positive, one negative); the
complex pair is inside the unit circle, so the pair route is not used.
-/

open Polynomial

namespace CoincidenceCount.Row3

/-- The coefficients `(c₀, c₁, c₂, c₃)` of `f = X⁴ + c₃X³ + c₂X² + c₁X + c₀`. -/
def c : St := (-1, 0, -1, 0)

theorem f_eq : (X ^ 4 - X ^ 2 - 1 : ℤ[X]) = quartic c := by
  show (X ^ 4 - X ^ 2 - 1 : ℤ[X]) = X ^ 4 + C (0 : ℤ) * X ^ 3 + C (-1 : ℤ) * X ^ 2 + C (0 : ℤ) * X + C (-1 : ℤ)
  simp only [map_neg, map_one, map_zero]
  ring

/-- Integer enclosure (scale 10⁶) of the positive real root, its square and cube, and the threshold. -/
def tPos : RealTest := ⟨1000000, 1272019, 1272020, 1618032, 1618035, 2058167, 2058173, 3676214⟩

/-- The same for the negative real root (of modulus > 1). -/
def tNeg : RealTest := ⟨1000000, -1272020, -1272019, 1618032, 1618035, -2058173, -2058167, 3676214⟩

def tests : List RealTest := [tPos, tNeg]

/-- The 25 trimmed states, in the builder's order (the first is `0`), each with its weight
`u = A^40 𝟙 / gcd` (a right vector: `(A u)(s) = 2u(s₀) + u(s₁) + u(s₋₁)` over the live successors). -/
def live : List (St × ℕ) := [
    ((0, 0, 0, 0), 4309900560900), ((-1, 0, 0, 0), 1036949996610), ((1, 0, 0, 0), 1036949996610),
    ((-1, 1, 0, 0), 249487263169), ((0, 1, 0, 0), 1036949996610), ((1, 1, 0, 0), 249487263169),
    ((-1, 1, 1, 0), 619026226788), ((-1, -1, 1, 1), 1535923976976), ((0, -1, 0, 1), 2572873803720),
    ((1, -1, 0, 1), 619026226788), ((-1, 0, 1, 0), 2572873803720), ((-1, -1, 0, 1), 619026226788),
    ((0, -1, 0, 0), 1036949996610), ((1, -1, 0, 0), 249487263169), ((1, 1, -1, 0), 619026226788),
    ((-1, 1, 1, -1), 1535923976976), ((1, 0, -1, 0), 2572873803720), ((-1, 1, 0, -1), 619026226788),
    ((0, 1, 0, -1), 2572873803720), ((1, 1, 0, -1), 619026226788), ((-1, -1, 0, 0), 249487263169),
    ((1, -1, -1, 0), 619026226788), ((1, 1, -1, -1), 1535923976976), ((-1, -1, 1, 0), 619026226788),
    ((1, -1, -1, 1), 1535923976976)]

/-- The 72 states of the closure: every successor is again in the list or is killed by an integer test. -/
def trap : List St := [
    (-2, -1, 0, 0), (-2, -1, 0, 1), (-2, 0, -1, 0), (-2, 0, 0, 0), (-2, 1, 0, -1), (-2, 1, 0, 0),
    (-1, -2, 0, 0), (-1, -2, 1, 0), (-1, -1, -1, 1), (-1, -1, 1, 2), (-1, -1, 2, 0), (-1, -1, 2, 1),
    (-1, 0, -1, 0), (-1, 0, 0, -1), (-1, 0, 0, 1), (-1, 0, 1, -1), (-1, 0, 1, 1), (-1, 0, 2, 0),
    (-1, 1, -1, -1), (-1, 1, 1, -2), (-1, 1, 2, -1), (-1, 1, 2, 0), (-1, 2, 0, 0), (-1, 2, 1, 0),
    (0, -2, 0, 0), (0, -1, -1, 0), (0, -1, -1, 1), (0, -1, 0, -1), (0, -1, 0, 2), (0, -1, 1, 0),
    (0, -1, 1, 1), (0, 0, -2, 0), (0, 0, -1, -1), (0, 0, -1, 0), (0, 0, -1, 1), (0, 0, 0, -1),
    (0, 0, 0, 1), (0, 0, 1, -1), (0, 0, 1, 0), (0, 0, 1, 1), (0, 0, 2, 0), (0, 1, -1, -1), (0, 1, -1, 0),
    (0, 1, 0, -2), (0, 1, 0, 1), (0, 1, 1, -1), (0, 1, 1, 0), (0, 2, 0, 0), (1, -2, -1, 0),
    (1, -2, 0, 0), (1, -1, -2, 0), (1, -1, -2, 1), (1, -1, -1, 2), (1, -1, 1, 1), (1, 0, -2, 0),
    (1, 0, -1, -1), (1, 0, -1, 1), (1, 0, 0, -1), (1, 0, 0, 1), (1, 0, 1, 0), (1, 1, -2, -1),
    (1, 1, -2, 0), (1, 1, -1, -2), (1, 1, 1, -1), (1, 2, -1, 0), (1, 2, 0, 0), (2, -1, 0, 0),
    (2, -1, 0, 1), (2, 0, 0, 0), (2, 0, 1, 0), (2, 1, 0, -1), (2, 1, 0, 0)]

def p : ℕ := 24812
def q : ℕ := 10000

/-- The whole certificate, one kernel evaluation: the two root enclosures (sign change and interval
arithmetic), the closure of the trap, the live states' successors, the weight inequality
`q·(A u) ≤ p·u`, and the Taylor test at `4q/p`. -/
theorem row_ok : rowOK c tests trap live p q = true := by decide +kernel

/-- `qⁿ · Zₙ(f) ≤ pⁿ` in `ℕ`, for every `n`. -/
theorem Zn_le (n : ℕ) : q ^ n * ZnOf (X ^ 4 - X ^ 2 - 1 : ℤ[X]) n ≤ p ^ n := by
  rw [f_eq]
  exact ZnOf_le_of_rowOK c tests trap live p q row_ok n

/-- THE ROW.  For every positive root `β` of `f = X ^ 4 - X ^ 2 - 1` in a linearly ordered field and
every `n ≥ 1`, `Zₙ(f) < (4/β)ⁿ`. -/
theorem Zn_lt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 4 - β ^ 2 - 1 = 0) (n : ℕ) (hn : 1 ≤ n) :
    ((ZnOf (X ^ 4 - X ^ 2 - 1 : ℤ[X]) n : ℕ) : K) < (4 / β) ^ n := by
  rw [f_eq]
  refine ZnOf_lt_of_rowOK c tests trap live p q row_ok β hβ ?_ n hn
  show β ^ 4 + ((0 : ℤ) : K) * β ^ 3 + ((-1 : ℤ) : K) * β ^ 2 + ((0 : ℤ) : K) * β + ((-1 : ℤ) : K) = 0
  push_cast
  linear_combination hroot

/-- The same with `ZnOf` written out: the statement does not depend on where the definition lives. -/
theorem Zn_lt_unfolded {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 4 - β ^ 2 - 1 = 0) (n : ℕ) (hn : 1 ≤ n) :
    ((Nat.card {w : (Fin n → Fin 2) × (Fin n → Fin 2) //
      (X ^ 4 - X ^ 2 - 1 : ℤ[X]) ∣
        ∑ k : Fin n, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)} : ℕ) : K)
      < (4 / β) ^ n :=
  Zn_lt β hβ hroot n hn

/-! ### The hypotheses are not empty -/

/-- A positive real root exists, in the stated bracket (intermediate value theorem, through
`RealTest.exists_root`). -/
theorem exists_pos_root : ∃ β : ℝ, (1272019 : ℝ) ≤ 1000000 * β ∧ 1000000 * β ≤ 1272020
    ∧ β ^ 4 - β ^ 2 - 1 = 0 := by
  obtain ⟨r, hr0, he⟩ := RealTest.exists_root tPos c (by decide +kernel)
  have h1 : ((1272019 : ℤ) : ℝ) ≤ ((1000000 : ℤ) : ℝ) * r := he.h1l
  have h2 : ((1000000 : ℤ) : ℝ) * r ≤ ((1272020 : ℤ) : ℝ) := he.h1u
  have h3 : r ^ 4 + ((0 : ℤ) : ℝ) * r ^ 3 + ((-1 : ℤ) : ℝ) * r ^ 2 + ((0 : ℤ) : ℝ) * r + ((-1 : ℤ) : ℝ) = 0 := hr0
  push_cast at h1 h2 h3
  exact ⟨r, h1, h2, by linear_combination h3⟩

theorem Zn_lt_real_instance : ∃ β : ℝ, 0 < β ∧ β ^ 4 - β ^ 2 - 1 = 0 ∧
    ∀ n : ℕ, 1 ≤ n → ((ZnOf (X ^ 4 - X ^ 2 - 1 : ℤ[X]) n : ℕ) : ℝ) < (4 / β) ^ n := by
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
theorem Zn_small : ZnOf (X ^ 4 - X ^ 2 - 1 : ℤ[X]) 1 = 2 ∧ ZnOf (X ^ 4 - X ^ 2 - 1 : ℤ[X]) 2 = 4
    ∧ ZnOf (X ^ 4 - X ^ 2 - 1 : ℤ[X]) 3 = 8 ∧ ZnOf (X ^ 4 - X ^ 2 - 1 : ℤ[X]) 4 = 16
    ∧ ZnOf (X ^ 4 - X ^ 2 - 1 : ℤ[X]) 5 = 40 := by
  rw [f_eq]
  refine ⟨ZnOf_quartic_of_le_four c 1 (by norm_num), ZnOf_quartic_of_le_four c 2 (by norm_num),
    ZnOf_quartic_of_le_four c 3 (by norm_num), ZnOf_quartic_of_le_four c 4 (by norm_num), ?_⟩
  rw [ZnOf_quartic_five]
  exact count_five

/-! ### Controls -/

/-- The full-graph recursion itself, evaluated by the kernel (3ⁿ branches; no trap, no weights). -/
theorem fullWalks_spot : fullWalksG c 1 0 = 2 ∧ fullWalksG c 2 0 = 4 ∧ fullWalksG c 3 0 = 8 ∧ fullWalksG c 4 0 = 16 ∧ fullWalksG c 5 0 = 40 ∧ fullWalksG c 6 0 = 100 ∧ fullWalksG c 7 0 = 240 := by
  decide +kernel

/-- Sizes: 25 live states, 72 trap states, 30 (state, digit) pairs leaving the live set. -/
theorem sizes : live.length = 25 ∧ trap.length = 72
    ∧ (live.map fun e =>
        (([0, 1, -1] : List ℤ).filter fun d => !isLive live (stepG c e.1 d)).length).sum = 30 := by
  decide +kernel

/-- The successors of the trap states (three per state). -/
def trapSucc : List St := trap.flatMap fun s => [stepG c s 0, stepG c s 1, stepG c s (-1)]

/-- Tally: of the 216 successors of the trap, 100 are again in the trap, 50 are killed by the
positive-root test only, 50 by the negative-root test only, 16 by both. -/
theorem trap_tally : trapSucc.length = 216
    ∧ (trapSucc.filter fun s => decide (s ∈ trap)).length = 100
    ∧ (trapSucc.filter fun s => !decide (s ∈ trap) && tPos.check s && !tNeg.check s).length = 50
    ∧ (trapSucc.filter fun s => !decide (s ∈ trap) && !tPos.check s && tNeg.check s).length = 50
    ∧ (trapSucc.filter fun s => !decide (s ∈ trap) && tPos.check s && tNeg.check s).length = 16 := by
  decide +kernel

/-- Control: no live state is in the trap and none is killed by an integer test. -/
theorem live_not_dead :
    (live.all fun e => !decide (e.1 ∈ trap) && !chkReal tests e.1) = true := by decide +kernel

/-- Control: with `p` lowered to `24811` (just below the smallest ratio of the weight vector) the
certificate is REJECTED, so the weight inequality is really checked. -/
theorem cert_fails_below : certOK c (chkReal tests) trap live 24811 q = false := by decide +kernel

/-- Control: without the trap the certificate is REJECTED (the closure is really used). -/
theorem cert_fails_without_trap : certOK c (chkReal tests) [] live p q = false := by decide +kernel

/-- Control: without the archimedean tests the certificate is REJECTED. -/
theorem cert_fails_without_tests : certOK c (fun _ => false) trap live p q = false := by
  decide +kernel

/-- Control: with the positive-root test alone the certificate is REJECTED, and with the negative-root
test alone it is REJECTED: both real embeddings are needed for this certificate. -/
theorem cert_fails_with_one_test : certOK c (chkReal [tPos]) trap live p q = false
    ∧ certOK c (chkReal [tNeg]) trap live p q = false := by
  decide +kernel

end CoincidenceCount.Row3
