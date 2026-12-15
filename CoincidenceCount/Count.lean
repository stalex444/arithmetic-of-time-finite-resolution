module
public import CoincidenceCount.Audit
public import CoincidenceCount.ZnDef

@[expose] public section
/-!
# CoincidenceCount.Count

Algebra only, no inequalities.  `Zn n` (the count of pairs of 0/1 words whose difference polynomial
is divisible by `f`) is rewritten
  * as a weighted count over difference words `d ∈ {0, 1, −1}ⁿ` (weight 2 for each zero), and
  * as `fullWalks n 0`, the weighted number of walks of length `n` from the state `0` to the state
    `0` in the FULL state graph on `ℤ⁴` whose edges are `s → step s d` (`step` is the function of
    `CoincidenceCount/Audit.lean`), with weight 2 for `d = 0` and weight 1 for `d = ±1`: the same digits and
    weights as `inducedWeight` in `CoincidenceCount/Audit.lean`.
No statement here says that the nine states suffice; that is `CoincidenceCount/Dead.lean` and `CoincidenceCount/Assembly.lean`.
-/

open Polynomial

namespace CoincidenceCount

/-- Guard: `Zn`, written out (definitionally). -/
example : Zn = fun n : ℕ =>
    Nat.card {w : (Fin n → Fin 2) × (Fin n → Fin 2) //
      (X ^ 4 - X ^ 3 + X ^ 2 - X - 1 : ℤ[X]) ∣
        ∑ k : Fin n, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)} := rfl

/-! ### `f` and the states -/

theorem fPoly_monic : fPoly.Monic := by
  unfold fPoly
  monicity!

theorem fPoly_natDegree : fPoly.natDegree = 4 := by
  unfold fPoly
  compute_degree!

theorem toPoly_natDegree_le (s : St) : (toPoly s).natDegree ≤ 3 := by
  unfold toPoly
  compute_degree

theorem toPoly_zero : toPoly 0 = 0 := by
  simp [toPoly]

theorem toPoly_eq_zero_iff (s : St) : toPoly s = 0 ↔ s = 0 := by
  constructor
  · intro h
    obtain ⟨a, b, c, d⟩ := s
    have h0 : (toPoly (a, b, c, d)).coeff 0 = 0 := by rw [h]; simp
    have h1 : (toPoly (a, b, c, d)).coeff 1 = 0 := by rw [h]; simp
    have h2 : (toPoly (a, b, c, d)).coeff 2 = 0 := by rw [h]; simp
    have h3 : (toPoly (a, b, c, d)).coeff 3 = 0 := by rw [h]; simp
    simp only [toPoly, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    subst h0 h1 h2 h3
    rfl
  · rintro rfl
    exact toPoly_zero

/-- A state is divisible by `f` (as a polynomial of degree `≤ 3`) exactly when it is zero. -/
theorem fPoly_dvd_toPoly_iff (s : St) : fPoly ∣ toPoly s ↔ s = 0 := by
  constructor
  · intro h
    by_contra hs
    have hne : toPoly s ≠ 0 := fun h0 => hs ((toPoly_eq_zero_iff s).1 h0)
    have hlt : (toPoly s).natDegree < fPoly.natDegree := by
      rw [fPoly_natDegree]
      exact lt_of_le_of_lt (toPoly_natDegree_le s) (by norm_num)
    exact fPoly_monic.not_dvd_of_natDegree_lt hne hlt h
  · rintro rfl
    rw [toPoly_zero]
    exact dvd_zero _

/-- `step_spec` of `CoincidenceCount/Audit.lean`, with `f` named. -/
theorem step_spec' (h : St) (d : ℤ) :
    X * toPoly h + C d = toPoly (step h d) + C h.2.2.2 * fPoly := by
  unfold fPoly
  exact step_spec h d

/-! ### A weighted count over words in a finite alphabet -/

open Classical in
/-- Words `w` of length `n` over a finite alphabet `α` with digit map `δ` and weight `ω`: the sum of
`∏ₖ ω (w k)` over the words with `f ∣ Xⁿ · s + Σₖ δ(w k) Xᵏ`. -/
noncomputable def WC {α : Type} [Fintype α] (δ : α → ℤ) (ω : α → ℕ) (n : ℕ) (s : St) : ℕ :=
  ∑ w : Fin n → α,
    if fPoly ∣ X ^ n * toPoly s + ∑ k : Fin n, C (δ (w k)) * X ^ (k : ℕ)
    then ∏ k : Fin n, ω (w k) else 0

theorem WC_zero {α : Type} [Fintype α] (δ : α → ℤ) (ω : α → ℕ) (s : St) :
    WC δ ω 0 s = if s = 0 then 1 else 0 := by
  classical
  unfold WC
  by_cases hs : s = 0
  · subst hs
    simp [toPoly_zero]
  · simp [hs, fPoly_dvd_toPoly_iff]

/-- The transfer recursion: the top digit (index `n`, read first by Horner) moves the state by
`step`. -/
theorem WC_succ {α : Type} [Fintype α] (δ : α → ℤ) (ω : α → ℕ) (n : ℕ) (s : St) :
    WC δ ω (n + 1) s = ∑ a, ω a * WC δ ω n (step s (δ a)) := by
  classical
  have hsplit : ∀ F : (Fin (n + 1) → α) → ℕ,
      ∑ w : Fin (n + 1) → α, F w
        = ∑ a : α, ∑ w : Fin n → α, F (Fin.snoc (α := fun _ : Fin (n + 1) => α) w a) := by
    intro F
    calc ∑ w : Fin (n + 1) → α, F w
        = ∑ p : α × (Fin n → α), F (Fin.snoc (α := fun _ : Fin (n + 1) => α) p.2 p.1) :=
          (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) => α)) _ _ (fun p => rfl)).symm
      _ = ∑ a : α, ∑ w : Fin n → α, F (Fin.snoc (α := fun _ : Fin (n + 1) => α) w a) :=
          Fintype.sum_prod_type _
  unfold WC
  rw [hsplit]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hpoly : X ^ (n + 1) * toPoly s
        + ∑ k : Fin (n + 1),
            C (δ (Fin.snoc (α := fun _ : Fin (n + 1) => α) w a k)) * X ^ (k : ℕ)
      = (X ^ n * toPoly (step s (δ a)) + ∑ k : Fin n, C (δ (w k)) * X ^ (k : ℕ))
        + fPoly * (C s.2.2.2 * X ^ n) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    linear_combination (X ^ n) * step_spec' s (δ a)
  have hdvd : (fPoly ∣ X ^ (n + 1) * toPoly s
        + ∑ k : Fin (n + 1),
            C (δ (Fin.snoc (α := fun _ : Fin (n + 1) => α) w a k)) * X ^ (k : ℕ))
      ↔ (fPoly ∣ X ^ n * toPoly (step s (δ a)) + ∑ k : Fin n, C (δ (w k)) * X ^ (k : ℕ)) := by
    rw [hpoly]
    exact dvd_add_left (dvd_mul_right _ _)
  have hprod : ∏ k : Fin (n + 1), ω (Fin.snoc (α := fun _ : Fin (n + 1) => α) w a k)
      = ω a * ∏ k : Fin n, ω (w k) := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    ring
  by_cases hc : fPoly ∣ X ^ n * toPoly (step s (δ a)) + ∑ k : Fin n, C (δ (w k)) * X ^ (k : ℕ)
  · rw [if_pos (hdvd.2 hc), if_pos hc, hprod]
  · rw [if_neg (fun h => hc (hdvd.1 h)), if_neg hc, mul_zero]

/-! ### The full state graph -/

/-- The weighted number of walks of length `n` from the state `s` to the state `0` in the FULL
state graph on `ℤ⁴`: from every state `s` there are three edges, `s → step s 0` of weight 2 and
`s → step s 1`, `s → step s (−1)` of weight 1 (first-step recursion). -/
def fullWalks : ℕ → St → ℕ
  | 0, s => if s = 0 then 1 else 0
  | n + 1, s => 2 * fullWalks n (step s 0) + fullWalks n (step s 1) + fullWalks n (step s (-1))

theorem fullWalks_zero (s : St) : fullWalks 0 s = if s = 0 then 1 else 0 := rfl

theorem fullWalks_succ (n : ℕ) (s : St) :
    fullWalks (n + 1) s
      = 2 * fullWalks n (step s 0) + fullWalks n (step s 1) + fullWalks n (step s (-1)) := rfl

/-- The digit difference `i − j` of a pair of binary digits. -/
def dig2 (p : Fin 2 × Fin 2) : ℤ := ((p.1 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ)

/-- The three digit differences, in the order `0, 1, −1`. -/
def dig3 : Fin 3 → ℤ := ![0, 1, -1]

/-- Their weights: the number of pairs of binary digits with that difference. -/
def wt3 : Fin 3 → ℕ := ![2, 1, 1]

theorem WC_dig2 (n : ℕ) (s : St) : WC dig2 (fun _ => 1) n s = fullWalks n s := by
  induction n generalizing s with
  | zero => rw [WC_zero, fullWalks_zero]
  | succ n ih =>
    rw [WC_succ, Fintype.sum_prod_type, fullWalks_succ]
    simp only [Fin.sum_univ_two, ih, one_mul]
    have e00 : dig2 (0, 0) = 0 := by decide
    have e01 : dig2 (0, 1) = -1 := by decide
    have e10 : dig2 (1, 0) = 1 := by decide
    have e11 : dig2 (1, 1) = 0 := by decide
    rw [e00, e01, e10, e11]
    ring

theorem WC_dig3 (n : ℕ) (s : St) : WC dig3 wt3 n s = fullWalks n s := by
  induction n generalizing s with
  | zero => rw [WC_zero, fullWalks_zero]
  | succ n ih =>
    rw [WC_succ, fullWalks_succ]
    simp only [Fin.sum_univ_three, ih]
    have d0 : dig3 0 = 0 := by decide
    have d1 : dig3 1 = 1 := by decide
    have d2 : dig3 2 = -1 := by decide
    have w0 : wt3 0 = 2 := by decide
    have w1 : wt3 1 = 1 := by decide
    have w2 : wt3 2 = 1 := by decide
    rw [d0, d1, d2, w0, w1, w2]
    ring

theorem Zn_eq_WC (n : ℕ) : Zn n = WC dig2 (fun _ => 1) n 0 := by
  classical
  unfold Zn WC
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  refine (Fintype.sum_equiv
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 2) (fun _ => Fin 2)) _ _
    (fun w => ?_)).symm
  simp [toPoly_zero, dig2]

/-! ### Part (a), the two statements -/

/-- (a), second form.  `Zₙ(f)` is the weighted number of walks of length `n` from `0` to `0` in the
full state graph on `ℤ⁴` with the step function `step` of `CoincidenceCount/Audit.lean`. -/
theorem Zn_eq_fullWalks (n : ℕ) : Zn n = fullWalks n 0 := by
  rw [Zn_eq_WC, WC_dig2]

open Classical in
/-- (a), first form.  `Zₙ(f)` is the weighted count over difference words `d ∈ {0, 1, −1}ⁿ`
(coded by `Fin 3` through `dig3`) with `f ∣ Σₖ dₖ Xᵏ`, each word counted with weight
`∏ₖ wt3 (d k)`, that is, 2 for each zero. -/
theorem Zn_eq_diffWords (n : ℕ) :
    Zn n = ∑ d : Fin n → Fin 3,
      if fPoly ∣ ∑ k : Fin n, C (dig3 (d k)) * X ^ (k : ℕ) then ∏ k : Fin n, wt3 (d k) else 0 := by
  rw [Zn_eq_fullWalks, ← WC_dig3]
  unfold WC
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [toPoly_zero]

end CoincidenceCount
