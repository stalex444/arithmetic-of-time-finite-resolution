module
public import CoincidenceCount.Gen.Pair

@[expose] public section
/-!
# CoincidenceCount.Rows.RowQEncl

THE ROW'S OWN ARCHIMEDEAN INPUT for f = X⁴ − X − 1 (coefficient tuple c = (c₀, c₁, c₂, c₃) = (-1, -1, 0, 0)):
a real quadratic factor `X² − tX + m` of `f` (the complex pair, |z|² = m ≈ 1.130685, t ≈ −0.496252) with
the enclosures the pair test `P` needs.  Hand-written; the only analysis is ONE use of the intermediate
value theorem, on the resolvent `s⁶ + 4s² − 1` of `s = −t` over an interval of width 10⁻¹².
  f = (X² − tX + m)(X² + tX + t² − m),   m = (t³ − 1)/(2t),   t⁶ + 4t² − 1 = 0.
-/

open Polynomial

namespace CoincidenceCount.RowQ

/-- The coefficients `(c₀, c₁, c₂, c₃)` of `f = X⁴ + c₃X³ + c₂X² + c₁X + c₀ = X⁴ − X − 1`. -/
def c : St := (-1, -1, 0, 0)

/-- The pair test at scale 10⁶: enclosures of `m, m², m³, t, t² − 2m, t³ − 3tm, mt, mt² − 2m², m²t`
(each of width 10⁻⁶) and the threshold `K = 249.304025`. -/
def P : PairTest := ⟨1000000, 1130685, 1130686, 1278449, 1278450, 1445524, 1445525, -496253, -496252,
  -2015105, -2015104, 1561105, 1561106, -561106, -561105, -2278450, -2278449, -634434, -634433,
  249304025⟩

/-- The resolvent in `s = −t`: a root of `s⁶ + 4s² − 1` with
`0.496252125605 ≤ s ≤ 0.496252125606`. -/
theorem exists_resolvent_root : ∃ s : ℝ, (496252125605 : ℝ) ≤ 1000000000000 * s
    ∧ 1000000000000 * s ≤ 496252125606 ∧ s ^ 6 + 4 * s ^ 2 - 1 = 0 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 6 + 4 * x ^ 2 - 1)
      (Set.Icc (496252125605 / 1000000000000) (496252125606 / 1000000000000)) := by fun_prop
  have h := intermediate_value_Icc
    (show (496252125605 / 1000000000000 : ℝ) ≤ 496252125606 / 1000000000000 by norm_num) hcont
  have hmem : (0 : ℝ) ∈ Set.Icc
      ((fun x : ℝ => x ^ 6 + 4 * x ^ 2 - 1) (496252125605 / 1000000000000))
      ((fun x : ℝ => x ^ 6 + 4 * x ^ 2 - 1) (496252125606 / 1000000000000)) := by
    refine ⟨?_, ?_⟩ <;> norm_num
  obtain ⟨s, hs, hs0⟩ := h hmem
  have hl := hs.1
  have hh := hs.2
  exact ⟨s, by linarith, by linarith, hs0⟩

/-- The quadratic factor in the variables `s = −t > 0` and `m`, with `m` enclosed at scale 10¹²:
`m · 2s = s³ + 1`, `1.130685445460 ≤ m ≤ 1.130685445464`. -/
theorem exists_factor : ∃ s m : ℝ, (496252125605 : ℝ) ≤ 1000000000000 * s
    ∧ 1000000000000 * s ≤ 496252125606 ∧ (1130685445460 : ℝ) ≤ 1000000000000 * m
    ∧ 1000000000000 * m ≤ 1130685445464 ∧ m * (2 * s) = s ^ 3 + 1 ∧ s ^ 6 + 4 * s ^ 2 - 1 = 0 := by
  obtain ⟨s, hsl, hsh, hG⟩ := exists_resolvent_root
  have hs0 : (0 : ℝ) < s := by linarith
  have h2s : (0 : ℝ) < 2 * s := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m * (2 * s) = s ^ 3 + 1 :=
    ⟨(s ^ 3 + 1) / (2 * s), div_mul_cancel₀ _ h2s.ne'⟩
  have hS0 : (0 : ℝ) ≤ 1000000000000 * s := by linarith
  have hS2 : (0 : ℝ) < 2 * (1000000000000 * s) := by linarith
  have s3l : (496252125605 : ℝ) ^ 3 ≤ (1000000000000 * s) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hsl 3
  have s3h : (1000000000000 * s) ^ 3 ≤ (496252125606 : ℝ) ^ 3 := pow_le_pow_left₀ hS0 hsh 3
  have hml : (1130685445460 : ℝ) ≤ 1000000000000 * m := by
    by_contra hcon
    have hcon' : 1000000000000 * m < 1130685445460 := not_le.mp hcon
    have h1 : (1000000000000 * m) * (2 * (1000000000000 * s))
        < 1130685445460 * (2 * (1000000000000 * s)) := mul_lt_mul_of_pos_right hcon' hS2
    have h2 : (1130685445460 : ℝ) * (2 * (1000000000000 * s))
        ≤ 1130685445460 * (2 * 496252125606) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    linarith
  have hmh : 1000000000000 * m ≤ 1130685445464 := by
    by_contra hcon
    have hcon' : (1130685445464 : ℝ) < 1000000000000 * m := not_le.mp hcon
    have h1 : 1130685445464 * (2 * (1000000000000 * s))
        < (1000000000000 * m) * (2 * (1000000000000 * s)) := mul_lt_mul_of_pos_right hcon' hS2
    have h2 : (1130685445464 : ℝ) * (2 * 496252125605)
        ≤ 1130685445464 * (2 * (1000000000000 * s)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    linarith
  exact ⟨s, m, hsl, hsh, hml, hmh, hm, hG⟩

/-- THE ENCLOSURE: the row's own archimedean statement, as `CoincidenceCount/Gen/Pair.lean` asks for it.
`t = −s` is negative here. -/
theorem encl : ∃ t m : ℝ, P.Encl c t m := by
  obtain ⟨s, m, hsl, hsh, hml, hmh, hm, hG⟩ := exists_factor
  have hs0 : (0 : ℝ) < s := by linarith
  have hS0 : (0 : ℝ) ≤ 1000000000000 * s := by linarith
  have hY0 : (0 : ℝ) ≤ 1000000000000 * m := by linarith
  have s2l : (496252125605 : ℝ) ^ 2 ≤ (1000000000000 * s) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hsl 2
  have s2h : (1000000000000 * s) ^ 2 ≤ (496252125606 : ℝ) ^ 2 := pow_le_pow_left₀ hS0 hsh 2
  have s3l : (496252125605 : ℝ) ^ 3 ≤ (1000000000000 * s) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hsl 3
  have s3h : (1000000000000 * s) ^ 3 ≤ (496252125606 : ℝ) ^ 3 := pow_le_pow_left₀ hS0 hsh 3
  have m2l : (1130685445460 : ℝ) ^ 2 ≤ (1000000000000 * m) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hml 2
  have m2h : (1000000000000 * m) ^ 2 ≤ (1130685445464 : ℝ) ^ 2 := pow_le_pow_left₀ hY0 hmh 2
  have m3l : (1130685445460 : ℝ) ^ 3 ≤ (1000000000000 * m) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hml 3
  have m3h : (1000000000000 * m) ^ 3 ≤ (1130685445464 : ℝ) ^ 3 := pow_le_pow_left₀ hY0 hmh 3
  have msl : (1130685445460 : ℝ) * 496252125605 ≤ (1000000000000 * m) * (1000000000000 * s) :=
    mul_le_mul hml hsl (by norm_num) hY0
  have msh : (1000000000000 * m) * (1000000000000 * s) ≤ (1130685445464 : ℝ) * 496252125606 :=
    mul_le_mul hmh hsh hS0 (by norm_num)
  have ms2l : (1130685445460 : ℝ) * (496252125605 : ℝ) ^ 2
      ≤ (1000000000000 * m) * (1000000000000 * s) ^ 2 :=
    mul_le_mul hml s2l (by norm_num) hY0
  have ms2h : (1000000000000 * m) * (1000000000000 * s) ^ 2
      ≤ (1130685445464 : ℝ) * (496252125606 : ℝ) ^ 2 :=
    mul_le_mul hmh s2h (by positivity) (by norm_num)
  have m2sl : (1130685445460 : ℝ) ^ 2 * 496252125605
      ≤ (1000000000000 * m) ^ 2 * (1000000000000 * s) :=
    mul_le_mul m2l hsl (by norm_num) (by positivity)
  have m2sh : (1000000000000 * m) ^ 2 * (1000000000000 * s)
      ≤ (1130685445464 : ℝ) ^ 2 * 496252125606 :=
    mul_le_mul m2h hsh hS0 (by norm_num)
  have hg : (31580000 : ℝ) ≤ (m - 1) * 249304025 - 1000000 := by linarith
  have hg2 : (31580000 : ℝ) ^ 2 ≤ ((m - 1) * 249304025 - 1000000) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hg 2
  refine ⟨-s, m, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · show (0 : ℝ) < ((1000000 : ℤ) : ℝ)
    norm_num
  · show (-s) ^ 3 - 2 * (-s) * m + ((0 : ℤ) : ℝ) * ((-s) ^ 2 - m) + ((0 : ℤ) : ℝ) * (-s)
      + ((-1 : ℤ) : ℝ) = 0
    push_cast
    linear_combination hm
  · show -(m * (-s) ^ 2) + m ^ 2 - ((0 : ℤ) : ℝ) * ((-s) * m) - ((0 : ℤ) : ℝ) * m
      + ((-1 : ℤ) : ℝ) = 0
    have h2 : (2 * s) ^ 2 * (-(m * (-s) ^ 2) + m ^ 2 - 1) = 0 := by
      linear_combination (m * (2 * s) - s ^ 3 + 1) * hm - hG
    have h3 := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 (by linarith))
    push_cast
    linarith
  · show (-s) ^ 2 ≤ 4 * m
    linarith
  · show 0 < m
    linarith
  · show (0 : ℝ) ≤ ((249304025 : ℤ) : ℝ)
    norm_num
  · show ((1000000 : ℤ) : ℝ) ≤ (m - 1) * ((249304025 : ℤ) : ℝ)
    push_cast
    linarith
  · show 4 * ((249304025 : ℤ) : ℝ) * ((1000000 : ℤ) : ℝ)
      ≤ ((m - 1) * ((249304025 : ℤ) : ℝ) - ((1000000 : ℤ) : ℝ)) ^ 2
    push_cast
    linarith
  · show ((1130685 : ℤ) : ℝ) ≤ ((1000000 : ℤ) : ℝ) * m ∧ ((1000000 : ℤ) : ℝ) * m ≤ ((1130686 : ℤ) : ℝ)
    constructor <;> (push_cast; linarith)
  · show ((1278449 : ℤ) : ℝ) ≤ ((1000000 : ℤ) : ℝ) * m ^ 2
      ∧ ((1000000 : ℤ) : ℝ) * m ^ 2 ≤ ((1278450 : ℤ) : ℝ)
    constructor <;> (push_cast; linarith)
  · show ((1445524 : ℤ) : ℝ) ≤ ((1000000 : ℤ) : ℝ) * m ^ 3
      ∧ ((1000000 : ℤ) : ℝ) * m ^ 3 ≤ ((1445525 : ℤ) : ℝ)
    constructor <;> (push_cast; linarith)
  · show ((-496253 : ℤ) : ℝ) ≤ ((1000000 : ℤ) : ℝ) * (-s)
      ∧ ((1000000 : ℤ) : ℝ) * (-s) ≤ ((-496252 : ℤ) : ℝ)
    constructor <;> (push_cast; linarith)
  · show ((-2015105 : ℤ) : ℝ) ≤ ((1000000 : ℤ) : ℝ) * ((-s) ^ 2 - 2 * m)
      ∧ ((1000000 : ℤ) : ℝ) * ((-s) ^ 2 - 2 * m) ≤ ((-2015104 : ℤ) : ℝ)
    constructor <;> (push_cast; linarith)
  · show ((1561105 : ℤ) : ℝ) ≤ ((1000000 : ℤ) : ℝ) * ((-s) ^ 3 - 3 * (-s) * m)
      ∧ ((1000000 : ℤ) : ℝ) * ((-s) ^ 3 - 3 * (-s) * m) ≤ ((1561106 : ℤ) : ℝ)
    constructor <;> (push_cast; linarith)
  · show ((-561106 : ℤ) : ℝ) ≤ ((1000000 : ℤ) : ℝ) * (m * (-s))
      ∧ ((1000000 : ℤ) : ℝ) * (m * (-s)) ≤ ((-561105 : ℤ) : ℝ)
    constructor <;> (push_cast; linarith)
  · show ((-2278450 : ℤ) : ℝ) ≤ ((1000000 : ℤ) : ℝ) * (m * (-s) ^ 2 - 2 * m ^ 2)
      ∧ ((1000000 : ℤ) : ℝ) * (m * (-s) ^ 2 - 2 * m ^ 2) ≤ ((-2278449 : ℤ) : ℝ)
    constructor <;> (push_cast; linarith)
  · show ((-634434 : ℤ) : ℝ) ≤ ((1000000 : ℤ) : ℝ) * (m ^ 2 * (-s))
      ∧ ((1000000 : ℤ) : ℝ) * (m ^ 2 * (-s)) ≤ ((-634433 : ℤ) : ℝ)
    constructor <;> (push_cast; linarith)

/-- What the enclosure says in plain terms: `f` has a real quadratic factor `X² − tX + m` with no real
root (`t² < 4m`), `−0.496253 ≤ t ≤ −0.496252`, `1.130685 ≤ m ≤ 1.130686`; so the pair has `|z|² = m > 1`. -/
theorem encl_plain : ∃ t m : ℝ, (-496253 : ℝ) ≤ 1000000 * t ∧ 1000000 * t ≤ -496252
    ∧ (1130685 : ℝ) ≤ 1000000 * m ∧ 1000000 * m ≤ 1130686 ∧ t ^ 2 < 4 * m
    ∧ ∀ x : ℝ, x ^ 4 - x - 1 = (x ^ 2 - t * x + m) * (x ^ 2 + t * x + (t ^ 2 - m)) := by
  obtain ⟨t, m, h⟩ := encl
  have b1 : ((-496253 : ℤ) : ℝ) ≤ ((1000000 : ℤ) : ℝ) * t := h.bt.1
  have b2 : ((1000000 : ℤ) : ℝ) * t ≤ ((-496252 : ℤ) : ℝ) := h.bt.2
  have b3 : ((1130685 : ℤ) : ℝ) ≤ ((1000000 : ℤ) : ℝ) * m := h.bm.1
  have b4 : ((1000000 : ℤ) : ℝ) * m ≤ ((1130686 : ℤ) : ℝ) := h.bm.2
  have R1 : t ^ 3 - 2 * t * m + ((0 : ℤ) : ℝ) * (t ^ 2 - m) + ((0 : ℤ) : ℝ) * t
      + ((-1 : ℤ) : ℝ) = 0 := h.R1
  have R2 : -(m * t ^ 2) + m ^ 2 - ((0 : ℤ) : ℝ) * (t * m) - ((0 : ℤ) : ℝ) * m
      + ((-1 : ℤ) : ℝ) = 0 := h.R2
  push_cast at b1 b2 b3 b4 R1 R2
  refine ⟨t, m, b1, b2, b3, b4, ?_, ?_⟩
  · nlinarith [mul_nonneg (show (0 : ℝ) ≤ t + 1 by linarith) (show (0 : ℝ) ≤ -t by linarith)]
  · intro x
    linear_combination x * R1 + R2

end CoincidenceCount.RowQ
