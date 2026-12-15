module
public import CoincidenceCount.Gen.Real

@[expose] public section
/-!
# CoincidenceCount.Gen.Pair

THE PAIR CHECKER, general: the integer interval test of the 9-state row (`checkP`, `loP` of CoincidenceCount/Dead.lean)
with its constants as data (`PairTest`), and its soundness, for a real quadratic factor `X² − tX + m` of
any monic quartic `quartic c`.  Reuses, unchanged, `Npair`, `Npair_expand`, `mn`, `mn_le` of CoincidenceCount/Dead.lean.
  * `PairTest.Encl P c t m`: what a row must supply about its quadratic factor (the divisibility relations,
    `t² ≤ 4m`, `m > 0`, the threshold conditions, and enclosures of the nine coefficients of the norm form).
    This is "the row's own archimedean bounds"; its existence is NOT derived here.
  * `PairTest.check_sound`, `EPair_step`, `EPair_zero`.
  * `rowOKP` (a `Bool`) and `ZnOf_lt_of_rowOKP`: a row with real tests and one pair test.
-/

open Polynomial

namespace CoincidenceCount

structure PairTest where
  M : ℤ
  Lm : ℤ
  Um : ℤ
  Lm2 : ℤ
  Um2 : ℤ
  Lm3 : ℤ
  Um3 : ℤ
  Lt : ℤ
  Ut : ℤ
  L02 : ℤ
  U02 : ℤ
  L03 : ℤ
  U03 : ℤ
  L12 : ℤ
  U12 : ℤ
  L13 : ℤ
  U13 : ℤ
  L23 : ℤ
  U23 : ℤ
  KM : ℤ

namespace PairTest

/-- Integer lower bound for `M · N(s)`, `N` the norm form of the state at the quadratic factor. -/
def lo (P : PairTest) (s : St) : ℤ :=
  P.M * (s.1 * s.1) + mn (s.2.1 * s.2.1) P.Lm P.Um + mn (s.2.2.1 * s.2.2.1) P.Lm2 P.Um2
    + mn (s.2.2.2 * s.2.2.2) P.Lm3 P.Um3 + mn (s.1 * s.2.1) P.Lt P.Ut
    + mn (s.1 * s.2.2.1) P.L02 P.U02 + mn (s.1 * s.2.2.2) P.L03 P.U03
    + mn (s.2.1 * s.2.2.1) P.L12 P.U12 + mn (s.2.1 * s.2.2.2) P.L13 P.U13
    + mn (s.2.2.1 * s.2.2.2) P.L23 P.U23

/-- The pair test: it certifies `N(s) > KM / M`. -/
def check (P : PairTest) (s : St) : Bool := decide (P.KM < P.lo s)

/-- What a row supplies about its real quadratic factor `X² − tX + m` (threshold `K = KM / M`). -/
structure Encl (P : PairTest) (c : St) (t m : ℝ) : Prop where
  hM : (0 : ℝ) < (P.M : ℝ)
  R1 : t ^ 3 - 2 * t * m + (c.2.2.2 : ℝ) * (t ^ 2 - m) + (c.2.2.1 : ℝ) * t + (c.2.1 : ℝ) = 0
  R2 : -(m * t ^ 2) + m ^ 2 - (c.2.2.2 : ℝ) * (t * m) - (c.2.2.1 : ℝ) * m + (c.1 : ℝ) = 0
  hdisc : t ^ 2 ≤ 4 * m
  hm : 0 < m
  hKM0 : (0 : ℝ) ≤ (P.KM : ℝ)
  hK1 : (P.M : ℝ) ≤ (m - 1) * (P.KM : ℝ)
  hK2 : 4 * (P.KM : ℝ) * (P.M : ℝ) ≤ ((m - 1) * (P.KM : ℝ) - (P.M : ℝ)) ^ 2
  bm : (P.Lm : ℝ) ≤ (P.M : ℝ) * m ∧ (P.M : ℝ) * m ≤ (P.Um : ℝ)
  bm2 : (P.Lm2 : ℝ) ≤ (P.M : ℝ) * m ^ 2 ∧ (P.M : ℝ) * m ^ 2 ≤ (P.Um2 : ℝ)
  bm3 : (P.Lm3 : ℝ) ≤ (P.M : ℝ) * m ^ 3 ∧ (P.M : ℝ) * m ^ 3 ≤ (P.Um3 : ℝ)
  bt : (P.Lt : ℝ) ≤ (P.M : ℝ) * t ∧ (P.M : ℝ) * t ≤ (P.Ut : ℝ)
  b02 : (P.L02 : ℝ) ≤ (P.M : ℝ) * (t ^ 2 - 2 * m) ∧ (P.M : ℝ) * (t ^ 2 - 2 * m) ≤ (P.U02 : ℝ)
  b03 : (P.L03 : ℝ) ≤ (P.M : ℝ) * (t ^ 3 - 3 * t * m)
    ∧ (P.M : ℝ) * (t ^ 3 - 3 * t * m) ≤ (P.U03 : ℝ)
  b12 : (P.L12 : ℝ) ≤ (P.M : ℝ) * (m * t) ∧ (P.M : ℝ) * (m * t) ≤ (P.U12 : ℝ)
  b13 : (P.L13 : ℝ) ≤ (P.M : ℝ) * (m * t ^ 2 - 2 * m ^ 2)
    ∧ (P.M : ℝ) * (m * t ^ 2 - 2 * m ^ 2) ≤ (P.U13 : ℝ)
  b23 : (P.L23 : ℝ) ≤ (P.M : ℝ) * (m ^ 2 * t) ∧ (P.M : ℝ) * (m ^ 2 * t) ≤ (P.U23 : ℝ)

theorem lo_le (P : PairTest) (c : St) (t m : ℝ) (h : P.Encl c t m) (s : St) :
    ((P.lo s : ℤ) : ℝ) ≤ (P.M : ℝ) * Npair t m s := by
  have c11 := mn_le (s.2.1 * s.2.1) P.Lm P.Um ((P.M : ℝ) * m) h.bm.1 h.bm.2
  have c22 := mn_le (s.2.2.1 * s.2.2.1) P.Lm2 P.Um2 ((P.M : ℝ) * m ^ 2) h.bm2.1 h.bm2.2
  have c33 := mn_le (s.2.2.2 * s.2.2.2) P.Lm3 P.Um3 ((P.M : ℝ) * m ^ 3) h.bm3.1 h.bm3.2
  have c01 := mn_le (s.1 * s.2.1) P.Lt P.Ut ((P.M : ℝ) * t) h.bt.1 h.bt.2
  have c02 := mn_le (s.1 * s.2.2.1) P.L02 P.U02 ((P.M : ℝ) * (t ^ 2 - 2 * m)) h.b02.1 h.b02.2
  have c03 := mn_le (s.1 * s.2.2.2) P.L03 P.U03 ((P.M : ℝ) * (t ^ 3 - 3 * t * m)) h.b03.1 h.b03.2
  have c12 := mn_le (s.2.1 * s.2.2.1) P.L12 P.U12 ((P.M : ℝ) * (m * t)) h.b12.1 h.b12.2
  have c13 := mn_le (s.2.1 * s.2.2.2) P.L13 P.U13 ((P.M : ℝ) * (m * t ^ 2 - 2 * m ^ 2))
    h.b13.1 h.b13.2
  have c23 := mn_le (s.2.2.1 * s.2.2.2) P.L23 P.U23 ((P.M : ℝ) * (m ^ 2 * t)) h.b23.1 h.b23.2
  rw [Npair_expand]
  unfold lo
  push_cast at c11 c22 c33 c01 c02 c03 c12 c13 c23 ⊢
  linarith

theorem check_sound (P : PairTest) (c : St) (t m : ℝ) (h : P.Encl c t m) (s : St)
    (hc : P.check s = true) : (P.KM : ℝ) / (P.M : ℝ) < Npair t m s := by
  unfold check at hc
  rw [decide_eq_true_eq] at hc
  have h1 : ((P.KM : ℤ) : ℝ) < ((P.lo s : ℤ) : ℝ) := by exact_mod_cast hc
  have h2 := P.lo_le c t m h s
  rw [div_lt_iff₀ h.hM]
  linarith

theorem Encl.hK1' {P : PairTest} {c : St} {t m : ℝ} (h : P.Encl c t m) :
    1 ≤ (m - 1) * ((P.KM : ℝ) / (P.M : ℝ)) := by
  have h1 := h.hK1
  rw [mul_div_assoc', le_div_iff₀ h.hM]
  linarith

theorem Encl.hK2' {P : PairTest} {c : St} {t m : ℝ} (h : P.Encl c t m) :
    4 * ((P.KM : ℝ) / (P.M : ℝ)) ≤ ((m - 1) * ((P.KM : ℝ) / (P.M : ℝ)) - 1) ^ 2 := by
  have hM0 : (P.M : ℝ) ≠ 0 := h.hM.ne'
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (P.KM : ℝ) / (P.M : ℝ) := ⟨_, rfl⟩
  have hKM : (P.KM : ℝ) = K * (P.M : ℝ) := by
    rw [hK, div_mul_cancel₀ _ hM0]
  have h2 := h.hK2
  rw [hKM] at h2
  have h3 : (P.M : ℝ) ^ 2 * (4 * K) ≤ (P.M : ℝ) ^ 2 * (((m - 1) * K - 1) ^ 2) := by
    nlinarith [h2]
  rw [← hK]
  exact le_of_mul_le_mul_left h3 (pow_pos h.hM 2)

end PairTest

/-- A state killed at the complex pair: its norm form at a real quadratic factor exceeds the threshold. -/
def EPair (c : St) (P : PairTest) (s : St) : Prop :=
  ∃ t m : ℝ, P.Encl c t m ∧ (P.KM : ℝ) / (P.M : ℝ) < Npair t m s

theorem EPair_zero (c : St) (P : PairTest) : ¬ EPair c P 0 := by
  rintro ⟨t, m, he, h⟩
  have h0 : Npair t m 0 = 0 := by norm_num [Npair, Nf, prA, prB]
  rw [h0] at h
  have h1 := div_nonneg he.hKM0 he.hM.le
  linarith

theorem EPair_step (c : St) (P : PairTest) (s : St) (d : ℤ) (hd : d = 0 ∨ d = 1 ∨ d = -1)
    (h : EPair c P s) : EPair c P (stepG c s d) := by
  obtain ⟨t, m, he, hs⟩ := h
  exact ⟨t, m, he, Npair_stepG c t m _ he.R1 he.R2 he.hdisc he.hK1' he.hK2' he.hm s d hd hs⟩

/-! ## A row with real tests and one pair test -/

def chkRP (tests : List RealTest) (P : PairTest) (s : St) : Bool := chkReal tests s || P.check s

def rowOKP (c : St) (tests : List RealTest) (P : PairTest) (trap : List St)
    (live : List (St × ℕ)) (p q : ℕ) : Bool :=
  (tests.all fun t => t.rootOK c) && certOK c (chkRP tests P) trap live p q
    && decide (0 < p) && decide (0 < q) && taylorOK c (4 * (q : ℤ)) (p : ℤ)

theorem chkRP_sound (c : St) (tests : List RealTest) (P : PairTest)
    (htests : (tests.all fun t => t.rootOK c) = true) (hP : ∃ t m : ℝ, P.Encl c t m)
    (s : St) (hs : chkRP tests P s = true) : EReal c s ∨ EPair c P s := by
  simp only [chkRP, Bool.or_eq_true] at hs
  rcases hs with hs | hs
  · exact Or.inl (chkReal_sound c tests htests s hs)
  · obtain ⟨t, m, he⟩ := hP
    exact Or.inr ⟨t, m, he, P.check_sound c t m he s hs⟩

theorem ZnOf_le_of_rowOKP (c : St) (tests : List RealTest) (P : PairTest) (trap : List St)
    (live : List (St × ℕ)) (p q : ℕ) (hP : ∃ t m : ℝ, P.Encl c t m)
    (h : rowOKP c tests P trap live p q = true) (n : ℕ) :
    q ^ n * ZnOf (quartic c) n ≤ p ^ n := by
  simp only [rowOKP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨htests, hcert⟩, hp⟩, hq⟩, hT⟩ := h
  exact ZnOf_le_of_cert c (fun s => EReal c s ∨ EPair c P s)
    (fun h0 => h0.elim (EReal_zero c) (EPair_zero c P))
    (fun s d hd hs => hs.elim (fun h1 => Or.inl (EReal_step c s d hd h1))
      (fun h1 => Or.inr (EPair_step c P s d hd h1)))
    (chkRP tests P) (chkRP_sound c tests P htests hP) trap live p q hcert n

theorem ZnOf_lt_of_rowOKP {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c : St) (tests : List RealTest) (P : PairTest) (trap : List St) (live : List (St × ℕ))
    (p q : ℕ) (hP : ∃ t m : ℝ, P.Encl c t m) (h : rowOKP c tests P trap live p q = true)
    (β : K) (hβ : 0 < β) (hroot : evq c β = 0) (n : ℕ) (hn : 1 ≤ n) :
    ((ZnOf (quartic c) n : ℕ) : K) < (4 / β) ^ n := by
  simp only [rowOKP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨htests, hcert⟩, hp⟩, hq⟩, hT⟩ := h
  exact ZnOf_lt_of_cert c (fun s => EReal c s ∨ EPair c P s)
    (fun h0 => h0.elim (EReal_zero c) (EPair_zero c P))
    (fun s d hd hs => hs.elim (fun h1 => Or.inl (EReal_step c s d hd h1))
      (fun h1 => Or.inr (EPair_step c P s d hd h1)))
    (chkRP tests P) (chkRP_sound c tests P htests hP) trap live p q hcert hp hq hT β hβ hroot n hn

end CoincidenceCount
