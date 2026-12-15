module
public import CoincidenceCount.Gen.Cert
public import CoincidenceCount.Dead

@[expose] public section
/-!
# CoincidenceCount.Gen.Real

THE ARCHIMEDEAN ROUTES, general, for a monic quartic `quartic c`.  Reuses, unchanged, `evR`, `evR_neg`,
`mn`, `mn_le`, `prA`, `prB`, `Npair`, `Nf_step` of CoincidenceCount/Dead.lean (none of them mentions `f`).
  * Real route for ANY real root `r` with `|r| > 1`, positive or negative: `Ear_step`, `Ear_zero`.
  * `RealTest`: an integer interval test at scale `M` (bounds for `M·r`, `M·r²`, `M·r³`, threshold `T`);
    `RealTest.check_sound`; `RealTest.rootOK` (a `Bool`: the sign change of the quartic across
    `[L1/M, U1/M]` and the arithmetic of the bounds) and `RealTest.exists_root` (the intermediate value
    theorem, once, for all rows).
  * `rowOK` (a `Bool`) and `ZnOf_lt_of_rowOK`: a row whose expanding conjugates are all REAL costs its data
    and one kernel evaluation of `rowOK`.
  * Pair route, the step lemma: `Npair_stepG` (for a real quadratic factor `X² − tX + m` of `quartic c`).
    Its interval checker, as data, with soundness, is in CoincidenceCount/Gen/Pair.lean.
-/

open Polynomial

namespace CoincidenceCount

/-! ## The real route, for any real root of modulus > 1 -/

theorem evR_stepG (c : St) (r : ℝ) (hroot : evq c r = 0) (s : St) (d : ℤ) :
    evR r (stepG c s d) = r * evR r s + d := by
  obtain ⟨a, b, e, g⟩ := s
  obtain ⟨c0, c1, c2, c3⟩ := c
  simp only [evq] at hroot
  simp only [evR, stepG, stepXG]
  push_cast
  linear_combination (-(g : ℝ)) * hroot

def Ear (r : ℝ) (s : St) : Prop := 1 < (|r| - 1) * |evR r s|

theorem Ear_step (c : St) (r : ℝ) (hr : 1 < |r|) (hroot : evq c r = 0) (s : St) (d : ℤ)
    (hd : d = 0 ∨ d = 1 ∨ d = -1) (h : Ear r s) : Ear r (stepG c s d) := by
  unfold Ear at h ⊢
  rw [evR_stepG c r hroot]
  have hd1 : |(d : ℝ)| ≤ 1 := by
    rcases hd with rfl | rfl | rfl <;> norm_num
  have h1 : |r| * |evR r s| - 1 ≤ |r * evR r s + d| := by
    have h3 := abs_sub_abs_le_abs_sub (r * evR r s) (-(d : ℝ))
    rw [abs_mul, abs_neg, sub_neg_eq_add] at h3
    linarith
  have hpos : 0 < |r| - 1 := by linarith
  have h2 : |evR r s| < |r * evR r s + d| := by nlinarith
  have h4 := mul_lt_mul_of_pos_left h2 hpos
  linarith

theorem Ear_zero (r : ℝ) : ¬ Ear r 0 := by
  intro h
  norm_num [Ear, evR] at h

structure RealTest where
  M : ℤ
  L1 : ℤ
  U1 : ℤ
  L2 : ℤ
  U2 : ℤ
  L3 : ℤ
  U3 : ℤ
  T : ℤ

namespace RealTest

def lo (t : RealTest) (s : St) : ℤ :=
  t.M * s.1 + mn s.2.1 t.L1 t.U1 + mn s.2.2.1 t.L2 t.U2 + mn s.2.2.2 t.L3 t.U3

def check (t : RealTest) (s : St) : Bool := decide (t.T < t.lo s) || decide (t.T < t.lo (-s))

structure Encl (t : RealTest) (r : ℝ) : Prop where
  hM : (0 : ℝ) < (t.M : ℝ)
  hr : 1 < |r|
  h1l : (t.L1 : ℝ) ≤ (t.M : ℝ) * r
  h1u : (t.M : ℝ) * r ≤ (t.U1 : ℝ)
  h2l : (t.L2 : ℝ) ≤ (t.M : ℝ) * r ^ 2
  h2u : (t.M : ℝ) * r ^ 2 ≤ (t.U2 : ℝ)
  h3l : (t.L3 : ℝ) ≤ (t.M : ℝ) * r ^ 3
  h3u : (t.M : ℝ) * r ^ 3 ≤ (t.U3 : ℝ)
  hT : (t.M : ℝ) ≤ (|r| - 1) * (t.T : ℝ)

theorem lo_le (t : RealTest) (r : ℝ) (h : t.Encl r) (s : St) :
    ((t.lo s : ℤ) : ℝ) ≤ (t.M : ℝ) * evR r s := by
  have m1 := mn_le s.2.1 t.L1 t.U1 ((t.M : ℝ) * r) h.h1l h.h1u
  have m2 := mn_le s.2.2.1 t.L2 t.U2 ((t.M : ℝ) * r ^ 2) h.h2l h.h2u
  have m3 := mn_le s.2.2.2 t.L3 t.U3 ((t.M : ℝ) * r ^ 3) h.h3l h.h3u
  unfold lo evR
  push_cast
  linarith

theorem check_sound (t : RealTest) (r : ℝ) (h : t.Encl r) (s : St) (hc : t.check s = true) :
    Ear r s := by
  have hpos : (0 : ℝ) < |r| - 1 := by linarith [h.hr]
  have key : ∀ s' : St, t.T < t.lo s' → 1 < (|r| - 1) * evR r s' := by
    intro s' hlt
    have h1 : ((t.T : ℤ) : ℝ) < ((t.lo s' : ℤ) : ℝ) := by exact_mod_cast hlt
    have h2 := t.lo_le r h s'
    have h3 : ((t.T : ℤ) : ℝ) < (t.M : ℝ) * evR r s' := lt_of_lt_of_le h1 h2
    have h4 := mul_lt_mul_of_pos_left h3 hpos
    have h5 : (t.M : ℝ) * 1 < (t.M : ℝ) * ((|r| - 1) * evR r s') := by
      have h6 := h.hT
      linarith
    exact lt_of_mul_lt_mul_left h5 h.hM.le
  unfold Ear
  unfold check at hc
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with hc | hc
  · exact lt_of_lt_of_le (key s hc) (mul_le_mul_of_nonneg_left (le_abs_self _) hpos.le)
  · have h' := key (-s) hc
    rw [evR_neg] at h'
    have habs : -evR r s ≤ |evR r s| := by
      rw [← abs_neg]
      exact le_abs_self _
    exact lt_of_lt_of_le h' (mul_le_mul_of_nonneg_left habs hpos.le)

def okPos (t : RealTest) : Bool :=
  decide (0 < t.M) && decide (t.M < t.L1) && decide (t.L2 * t.M ≤ t.L1 ^ 2)
    && decide (t.U1 ^ 2 ≤ t.U2 * t.M) && decide (t.L3 * t.M ^ 2 ≤ t.L1 ^ 3)
    && decide (t.U1 ^ 3 ≤ t.U3 * t.M ^ 2) && decide (t.M ^ 2 ≤ (t.L1 - t.M) * t.T)
    && decide (0 ≤ t.T)

theorem encl_of_pos (t : RealTest) (hok : t.okPos = true) (r : ℝ)
    (h1 : (t.L1 : ℝ) ≤ (t.M : ℝ) * r) (h2 : (t.M : ℝ) * r ≤ (t.U1 : ℝ)) : t.Encl r := by
  simp only [okPos, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hM, hML⟩, c2l⟩, c2u⟩, c3l⟩, c3u⟩, cT⟩, hT0⟩ := hok
  have hMR : (0 : ℝ) < (t.M : ℝ) := by exact_mod_cast hM
  have hMLR : (t.M : ℝ) < (t.L1 : ℝ) := by exact_mod_cast hML
  have c2lR : (t.L2 : ℝ) * (t.M : ℝ) ≤ (t.L1 : ℝ) ^ 2 := by exact_mod_cast c2l
  have c2uR : (t.U1 : ℝ) ^ 2 ≤ (t.U2 : ℝ) * (t.M : ℝ) := by exact_mod_cast c2u
  have c3lR : (t.L3 : ℝ) * (t.M : ℝ) ^ 2 ≤ (t.L1 : ℝ) ^ 3 := by exact_mod_cast c3l
  have c3uR : (t.U1 : ℝ) ^ 3 ≤ (t.U3 : ℝ) * (t.M : ℝ) ^ 2 := by exact_mod_cast c3u
  have cTR : (t.M : ℝ) ^ 2 ≤ ((t.L1 : ℝ) - (t.M : ℝ)) * (t.T : ℝ) := by exact_mod_cast cT
  have hT0R : (0 : ℝ) ≤ (t.T : ℝ) := by exact_mod_cast hT0
  have hL0 : (0 : ℝ) ≤ (t.L1 : ℝ) := by linarith
  have hx0 : (0 : ℝ) ≤ (t.M : ℝ) * r := by linarith
  have p2l : (t.L1 : ℝ) ^ 2 ≤ ((t.M : ℝ) * r) ^ 2 := pow_le_pow_left₀ hL0 h1 2
  have p2u : ((t.M : ℝ) * r) ^ 2 ≤ (t.U1 : ℝ) ^ 2 := pow_le_pow_left₀ hx0 h2 2
  have p3l : (t.L1 : ℝ) ^ 3 ≤ ((t.M : ℝ) * r) ^ 3 := pow_le_pow_left₀ hL0 h1 3
  have p3u : ((t.M : ℝ) * r) ^ 3 ≤ (t.U1 : ℝ) ^ 3 := pow_le_pow_left₀ hx0 h2 3
  have hr1 : 1 < r := by
    have h5 : (t.M : ℝ) * 1 < (t.M : ℝ) * r := by linarith
    exact lt_of_mul_lt_mul_left h5 hMR.le
  have habs : |r| = r := abs_of_pos (by linarith)
  refine ⟨hMR, by rw [habs]; exact hr1, h1, h2, ?_, ?_, ?_, ?_, ?_⟩
  · have h5 : (t.M : ℝ) * (t.L2 : ℝ) ≤ (t.M : ℝ) * ((t.M : ℝ) * r ^ 2) := by
      nlinarith [c2lR, p2l]
    exact le_of_mul_le_mul_left h5 hMR
  · have h5 : (t.M : ℝ) * ((t.M : ℝ) * r ^ 2) ≤ (t.M : ℝ) * (t.U2 : ℝ) := by
      nlinarith [c2uR, p2u]
    exact le_of_mul_le_mul_left h5 hMR
  · have h5 : (t.M : ℝ) ^ 2 * (t.L3 : ℝ) ≤ (t.M : ℝ) ^ 2 * ((t.M : ℝ) * r ^ 3) := by
      nlinarith [c3lR, p3l]
    exact le_of_mul_le_mul_left h5 (pow_pos hMR 2)
  · have h5 : (t.M : ℝ) ^ 2 * ((t.M : ℝ) * r ^ 3) ≤ (t.M : ℝ) ^ 2 * (t.U3 : ℝ) := by
      nlinarith [c3uR, p3u]
    exact le_of_mul_le_mul_left h5 (pow_pos hMR 2)
  · rw [habs]
    have h6 : ((t.L1 : ℝ) - (t.M : ℝ)) * (t.T : ℝ) ≤ ((t.M : ℝ) * r - (t.M : ℝ)) * (t.T : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hT0R
    have h5 : (t.M : ℝ) * (t.M : ℝ) ≤ (t.M : ℝ) * ((r - 1) * (t.T : ℝ)) := by
      nlinarith [cTR, h6]
    exact le_of_mul_le_mul_left h5 hMR

def mirror (t : RealTest) : RealTest := ⟨t.M, -t.U1, -t.L1, t.L2, t.U2, -t.U3, -t.L3, t.T⟩

theorem encl_of_neg (t : RealTest) (hok : t.mirror.okPos = true) (r : ℝ)
    (h1 : (t.L1 : ℝ) ≤ (t.M : ℝ) * r) (h2 : (t.M : ℝ) * r ≤ (t.U1 : ℝ)) : t.Encl r := by
  have g1 : ((t.mirror.L1 : ℤ) : ℝ) ≤ ((t.mirror.M : ℤ) : ℝ) * (-r) := by
    show ((-t.U1 : ℤ) : ℝ) ≤ ((t.M : ℤ) : ℝ) * (-r)
    push_cast
    linarith
  have g2 : ((t.mirror.M : ℤ) : ℝ) * (-r) ≤ ((t.mirror.U1 : ℤ) : ℝ) := by
    show ((t.M : ℤ) : ℝ) * (-r) ≤ ((-t.L1 : ℤ) : ℝ)
    push_cast
    linarith
  have h := t.mirror.encl_of_pos hok (-r) g1 g2
  have e3 : (-r) ^ 3 = -r ^ 3 := by ring
  have b1 : (0 : ℝ) < (t.M : ℝ) := h.hM
  have b2 : 1 < |r| := by
    have h5 := h.hr
    rwa [abs_neg] at h5
  have b5 : (t.L2 : ℝ) ≤ (t.M : ℝ) * r ^ 2 := by
    have h5 : (t.L2 : ℝ) ≤ (t.M : ℝ) * (-r) ^ 2 := h.h2l
    rwa [neg_sq] at h5
  have b6 : (t.M : ℝ) * r ^ 2 ≤ (t.U2 : ℝ) := by
    have h5 : (t.M : ℝ) * (-r) ^ 2 ≤ (t.U2 : ℝ) := h.h2u
    rwa [neg_sq] at h5
  have b7 : (t.L3 : ℝ) ≤ (t.M : ℝ) * r ^ 3 := by
    have h5 : (t.M : ℝ) * (-r) ^ 3 ≤ ((-t.L3 : ℤ) : ℝ) := h.h3u
    rw [e3] at h5
    push_cast at h5
    linarith
  have b8 : (t.M : ℝ) * r ^ 3 ≤ (t.U3 : ℝ) := by
    have h5 : ((-t.U3 : ℤ) : ℝ) ≤ (t.M : ℝ) * (-r) ^ 3 := h.h3l
    rw [e3] at h5
    push_cast at h5
    linarith
  have b9 : (t.M : ℝ) ≤ (|r| - 1) * (t.T : ℝ) := by
    have h5 : (t.M : ℝ) ≤ (|-r| - 1) * (t.T : ℝ) := h.hT
    rwa [abs_neg] at h5
  exact ⟨b1, b2, h1, h2, b5, b6, b7, b8, b9⟩

end RealTest

/-- `M⁴ · f(x / M)` as an integer. -/
def gInt (c : St) (M x : ℤ) : ℤ :=
  x ^ 4 + c.2.2.2 * x ^ 3 * M + c.2.2.1 * x ^ 2 * M ^ 2 + c.2.1 * x * M ^ 3 + c.1 * M ^ 4

def gReal (c : St) (M y : ℝ) : ℝ :=
  y ^ 4 + (c.2.2.2 : ℝ) * y ^ 3 * M + (c.2.2.1 : ℝ) * y ^ 2 * M ^ 2 + (c.2.1 : ℝ) * y * M ^ 3
    + (c.1 : ℝ) * M ^ 4

theorem gReal_continuous (c : St) (M : ℝ) : Continuous (fun y => gReal c M y) := by
  simp only [gReal]
  fun_prop

theorem gReal_int (c : St) (M x : ℤ) : gReal c (M : ℝ) (x : ℝ) = ((gInt c M x : ℤ) : ℝ) := by
  first
    | (simp only [gReal, gInt]; push_cast; ring)
    | (simp only [gReal, gInt]; push_cast)

theorem gReal_scale (c : St) (M r : ℝ) : gReal c M (M * r) = evq c r * M ^ 4 := by
  simp only [gReal, evq]
  ring

namespace RealTest

def signOK (t : RealTest) (c : St) : Bool :=
  decide (t.L1 ≤ t.U1)
    && (decide (gInt c t.M t.L1 ≤ 0 ∧ 0 ≤ gInt c t.M t.U1)
      || decide (gInt c t.M t.U1 ≤ 0 ∧ 0 ≤ gInt c t.M t.L1))

def rootOK (t : RealTest) (c : St) : Bool := (t.okPos || t.mirror.okPos) && t.signOK c

theorem exists_root (t : RealTest) (c : St) (h : t.rootOK c = true) :
    ∃ r : ℝ, evq c r = 0 ∧ t.Encl r := by
  simp only [rootOK, signOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hok, hLU, hsign⟩ := h
  have hM : (0 : ℤ) < t.M := by
    rcases hok with hok | hok
    · simp only [okPos, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact hok.1.1.1.1.1.1.1
    · simp only [okPos, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact hok.1.1.1.1.1.1.1
  have hMR : (0 : ℝ) < (t.M : ℝ) := by exact_mod_cast hM
  have hLUR : (t.L1 : ℝ) ≤ (t.U1 : ℝ) := by exact_mod_cast hLU
  have hcont : ContinuousOn (fun y => gReal c (t.M : ℝ) y) (Set.Icc (t.L1 : ℝ) (t.U1 : ℝ)) :=
    (gReal_continuous c (t.M : ℝ)).continuousOn
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ Set.Icc (t.L1 : ℝ) (t.U1 : ℝ), gReal c (t.M : ℝ) y = 0 := by
    rcases hsign with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have hmem : (0 : ℝ) ∈ Set.Icc (gReal c (t.M : ℝ) (t.L1 : ℝ))
          (gReal c (t.M : ℝ) (t.U1 : ℝ)) := by
        rw [gReal_int, gReal_int]
        exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
      exact intermediate_value_Icc hLUR hcont hmem
    · have hmem : (0 : ℝ) ∈ Set.Icc (gReal c (t.M : ℝ) (t.U1 : ℝ))
          (gReal c (t.M : ℝ) (t.L1 : ℝ)) := by
        rw [gReal_int, gReal_int]
        exact ⟨by exact_mod_cast hb, by exact_mod_cast ha⟩
      exact intermediate_value_Icc' hLUR hcont hmem
  have hyr : (t.M : ℝ) * (y / (t.M : ℝ)) = y := by
    field_simp
  have hroot : evq c (y / (t.M : ℝ)) = 0 := by
    have h4 := gReal_scale c (t.M : ℝ) (y / (t.M : ℝ))
    rw [hyr, hy0] at h4
    have hM4 : (t.M : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 hMR.ne'
    exact (mul_eq_zero.mp h4.symm).resolve_right hM4
  have e1 : (t.L1 : ℝ) ≤ (t.M : ℝ) * (y / (t.M : ℝ)) := by
    rw [hyr]
    exact hy.1
  have e2 : (t.M : ℝ) * (y / (t.M : ℝ)) ≤ (t.U1 : ℝ) := by
    rw [hyr]
    exact hy.2
  rcases hok with hok | hok
  · exact ⟨y / (t.M : ℝ), hroot, t.encl_of_pos hok _ e1 e2⟩
  · exact ⟨y / (t.M : ℝ), hroot, t.encl_of_neg hok _ e1 e2⟩

end RealTest

/-! ## A row whose only expanding conjugates are real -/

def EReal (c : St) (s : St) : Prop := ∃ r : ℝ, evq c r = 0 ∧ 1 < |r| ∧ Ear r s

def chkReal (tests : List RealTest) (s : St) : Bool := tests.any fun t => t.check s

def rowOK (c : St) (tests : List RealTest) (trap : List St) (live : List (St × ℕ)) (p q : ℕ) :
    Bool :=
  (tests.all fun t => t.rootOK c) && certOK c (chkReal tests) trap live p q
    && decide (0 < p) && decide (0 < q) && taylorOK c (4 * (q : ℤ)) (p : ℤ)

theorem EReal_zero (c : St) : ¬ EReal c 0 := by
  rintro ⟨r, -, -, h0⟩
  exact Ear_zero r h0

theorem EReal_step (c : St) (s : St) (d : ℤ) (hd : d = 0 ∨ d = 1 ∨ d = -1) (h : EReal c s) :
    EReal c (stepG c s d) := by
  obtain ⟨r, hr0, hr1, hs⟩ := h
  exact ⟨r, hr0, hr1, Ear_step c r hr1 hr0 s d hd hs⟩

theorem chkReal_sound (c : St) (tests : List RealTest)
    (htests : (tests.all fun t => t.rootOK c) = true) (s : St) (hs : chkReal tests s = true) :
    EReal c s := by
  simp only [chkReal, List.any_eq_true] at hs
  obtain ⟨t, ht, hts⟩ := hs
  obtain ⟨r, hr0, he⟩ := t.exists_root c (List.all_eq_true.mp htests t ht)
  exact ⟨r, hr0, he.hr, t.check_sound r he s hts⟩

theorem ZnOf_le_of_rowOK (c : St) (tests : List RealTest) (trap : List St)
    (live : List (St × ℕ)) (p q : ℕ) (h : rowOK c tests trap live p q = true) (n : ℕ) :
    q ^ n * ZnOf (quartic c) n ≤ p ^ n := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨htests, hcert⟩, hp⟩, hq⟩, hT⟩ := h
  exact ZnOf_le_of_cert c (EReal c) (EReal_zero c) (fun s d hd hs => EReal_step c s d hd hs)
    (chkReal tests) (chkReal_sound c tests htests) trap live p q hcert n

theorem ZnOf_lt_of_rowOK {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c : St) (tests : List RealTest) (trap : List St) (live : List (St × ℕ)) (p q : ℕ)
    (h : rowOK c tests trap live p q = true)
    (β : K) (hβ : 0 < β) (hroot : evq c β = 0) (n : ℕ) (hn : 1 ≤ n) :
    ((ZnOf (quartic c) n : ℕ) : K) < (4 / β) ^ n := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨htests, hcert⟩, hp⟩, hq⟩, hT⟩ := h
  exact ZnOf_lt_of_cert c (EReal c) (EReal_zero c) (fun s d hd hs => EReal_step c s d hd hs)
    (chkReal tests) (chkReal_sound c tests htests) trap live p q hcert hp hq hT β hβ hroot n hn

/-! ## The pair route, for any monic quartic: the step lemma (its checker is in CoincidenceCount/Gen/Pair.lean) -/

theorem prA_stepG (c : St) (t m : ℝ)
    (R1 : t ^ 3 - 2 * t * m + (c.2.2.2 : ℝ) * (t ^ 2 - m) + (c.2.2.1 : ℝ) * t + (c.2.1 : ℝ) = 0)
    (s : St) (d : ℤ) : prA t m (stepG c s d) = prA t m s * t + prB t m s := by
  obtain ⟨a, b, e, g⟩ := s
  obtain ⟨c0, c1, c2, c3⟩ := c
  simp only [prA, prB, stepG, stepXG] at R1 ⊢
  push_cast
  linear_combination (-(g : ℝ)) * R1

theorem prB_stepG (c : St) (t m : ℝ)
    (R2 : -(m * t ^ 2) + m ^ 2 - (c.2.2.2 : ℝ) * (t * m) - (c.2.2.1 : ℝ) * m + (c.1 : ℝ) = 0)
    (s : St) (d : ℤ) : prB t m (stepG c s d) = -(prA t m s * m) + d := by
  obtain ⟨a, b, e, g⟩ := s
  obtain ⟨c0, c1, c2, c3⟩ := c
  simp only [prA, prB, stepG, stepXG] at R2 ⊢
  push_cast
  linear_combination (-(g : ℝ)) * R2

theorem Npair_stepG (c : St) (t m K : ℝ)
    (R1 : t ^ 3 - 2 * t * m + (c.2.2.2 : ℝ) * (t ^ 2 - m) + (c.2.2.1 : ℝ) * t + (c.2.1 : ℝ) = 0)
    (R2 : -(m * t ^ 2) + m ^ 2 - (c.2.2.2 : ℝ) * (t * m) - (c.2.2.1 : ℝ) * m + (c.1 : ℝ) = 0)
    (hdisc : t ^ 2 ≤ 4 * m) (hK1 : 1 ≤ (m - 1) * K) (hK2 : 4 * K ≤ ((m - 1) * K - 1) ^ 2)
    (hm : 0 < m) (s : St) (d : ℤ) (hd : d = 0 ∨ d = 1 ∨ d = -1) (h : K < Npair t m s) :
    K < Npair t m (stepG c s d) := by
  unfold Npair at h ⊢
  rw [prA_stepG c t m R1, prB_stepG c t m R2]
  obtain ⟨h0, h1, h2⟩ := Nf_step t m K _ _ hdisc hK1 hK2 hm h
  rcases hd with rfl | rfl | rfl
  · rw [Int.cast_zero]; exact h0
  · rw [Int.cast_one]; exact h1
  · rw [Int.cast_neg, Int.cast_one]; exact h2

end CoincidenceCount
