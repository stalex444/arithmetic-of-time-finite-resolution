module
public import CoincidenceCount.Count
public import CoincidenceCount.Gen.ZnOf

@[expose] public section
/-!
# CoincidenceCount.Gen.Count

THE COUNT, general.  Reuses, unchanged, the row-independent definitions of the 9-state files:
`St`, `toPoly` (CoincidenceCount/Audit.lean), `dig2`, `dig3`, `wt3` and the three `toPoly` lemmas (CoincidenceCount/Count.lean).
  * For ANY `f : ℤ[X]` (no hypothesis): `ZnOf_eq_diffWords`, the weighted count over difference words.
    Route: `WCp`, a weighted count with a polynomial state and the exact recursion `P ↦ X·P + d`
    (`WCp_succ`), which needs nothing about `f`.
  * For a monic quartic `quartic c`: `stepG c` (multiplication by `X` modulo `quartic c`, then `+ d`),
    `fullWalksG c n s` (weighted walks of length `n` from `s` to `0` in the FULL graph on `ℤ⁴`), and
    `ZnOf_quartic_eq_fullWalksG : ZnOf (quartic c) n = fullWalksG c n 0`.
  * The 9-state row as an instance: `Zn_eq_fullWalksG`.
-/

open Polynomial

namespace CoincidenceCount

/-! ## Count, any f -/

theorem sum_snoc_splitG {α : Type} [Fintype α] (n : ℕ) (F : (Fin (n + 1) → α) → ℕ) :
    ∑ w : Fin (n + 1) → α, F w
      = ∑ a : α, ∑ w : Fin n → α, F (Fin.snoc (α := fun _ : Fin (n + 1) => α) w a) := by
  calc ∑ w : Fin (n + 1) → α, F w
      = ∑ p : α × (Fin n → α), F (Fin.snoc (α := fun _ : Fin (n + 1) => α) p.2 p.1) :=
        (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) => α)) _ _ (fun p => rfl)).symm
    _ = ∑ a : α, ∑ w : Fin n → α, F (Fin.snoc (α := fun _ : Fin (n + 1) => α) w a) :=
        Fintype.sum_prod_type _

open Classical in
noncomputable def WCp (f : ℤ[X]) {α : Type} [Fintype α] (δ : α → ℤ) (ω : α → ℕ) (n : ℕ)
    (P : ℤ[X]) : ℕ :=
  ∑ w : Fin n → α,
    if f ∣ X ^ n * P + ∑ k : Fin n, C (δ (w k)) * X ^ (k : ℕ)
    then ∏ k : Fin n, ω (w k) else 0

theorem WCp_zero_pos (f : ℤ[X]) {α : Type} [Fintype α] (δ : α → ℤ) (ω : α → ℕ) (P : ℤ[X])
    (h : f ∣ P) : WCp f δ ω 0 P = 1 := by
  classical
  unfold WCp
  simp [h]

theorem WCp_zero_neg (f : ℤ[X]) {α : Type} [Fintype α] (δ : α → ℤ) (ω : α → ℕ) (P : ℤ[X])
    (h : ¬ f ∣ P) : WCp f δ ω 0 P = 0 := by
  classical
  unfold WCp
  simp [h]

theorem WCp_succ (f : ℤ[X]) {α : Type} [Fintype α] (δ : α → ℤ) (ω : α → ℕ) (n : ℕ) (P : ℤ[X]) :
    WCp f δ ω (n + 1) P = ∑ a, ω a * WCp f δ ω n (X * P + C (δ a)) := by
  classical
  unfold WCp
  rw [sum_snoc_splitG]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hpoly : X ^ (n + 1) * P
        + ∑ k : Fin (n + 1),
            C (δ (Fin.snoc (α := fun _ : Fin (n + 1) => α) w a k)) * X ^ (k : ℕ)
      = X ^ n * (X * P + C (δ a)) + ∑ k : Fin n, C (δ (w k)) * X ^ (k : ℕ) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    ring
  have hprod : ∏ k : Fin (n + 1), ω (Fin.snoc (α := fun _ : Fin (n + 1) => α) w a k)
      = ω a * ∏ k : Fin n, ω (w k) := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    ring
  rw [hpoly, hprod]
  by_cases hc : f ∣ X ^ n * (X * P + C (δ a)) + ∑ k : Fin n, C (δ (w k)) * X ^ (k : ℕ)
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc, mul_zero]

theorem WCp_congr (f : ℤ[X]) {α : Type} [Fintype α] (δ : α → ℤ) (ω : α → ℕ) (n : ℕ)
    (P P' R : ℤ[X]) (h : P = P' + f * R) : WCp f δ ω n P = WCp f δ ω n P' := by
  classical
  unfold WCp
  refine Finset.sum_congr rfl fun w _ => ?_
  have hd : (f ∣ X ^ n * P + ∑ k : Fin n, C (δ (w k)) * X ^ (k : ℕ))
      ↔ (f ∣ X ^ n * P' + ∑ k : Fin n, C (δ (w k)) * X ^ (k : ℕ)) := by
    have e : X ^ n * P + ∑ k : Fin n, C (δ (w k)) * X ^ (k : ℕ)
        = (X ^ n * P' + ∑ k : Fin n, C (δ (w k)) * X ^ (k : ℕ)) + f * (X ^ n * R) := by
      rw [h]
      ring
    rw [e]
    exact dvd_add_left (dvd_mul_right _ _)
  by_cases hc : f ∣ X ^ n * P' + ∑ k : Fin n, C (δ (w k)) * X ^ (k : ℕ)
  · rw [if_pos (hd.2 hc), if_pos hc]
  · rw [if_neg (fun h' => hc (hd.1 h')), if_neg hc]

theorem ZnOf_eq_WCp (f : ℤ[X]) (n : ℕ) : ZnOf f n = WCp f dig2 (fun _ => 1) n 0 := by
  classical
  unfold ZnOf WCp
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  refine (Fintype.sum_equiv
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 2) (fun _ => Fin 2)) _ _
    (fun w => ?_)).symm
  simp [dig2]

theorem WCp_dig2_eq_dig3 (f : ℤ[X]) (n : ℕ) :
    ∀ P : ℤ[X], WCp f dig2 (fun _ => 1) n P = WCp f dig3 wt3 n P := by
  induction n with
  | zero =>
    intro P
    by_cases h : f ∣ P
    · rw [WCp_zero_pos f dig2 _ P h, WCp_zero_pos f dig3 _ P h]
    · rw [WCp_zero_neg f dig2 _ P h, WCp_zero_neg f dig3 _ P h]
  | succ n ih =>
    intro P
    rw [WCp_succ f dig2, WCp_succ f dig3, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, ih, one_mul]
    have e00 : dig2 (0, 0) = 0 := by decide
    have e01 : dig2 (0, 1) = -1 := by decide
    have e10 : dig2 (1, 0) = 1 := by decide
    have e11 : dig2 (1, 1) = 0 := by decide
    have d0 : dig3 0 = 0 := by decide
    have d1 : dig3 1 = 1 := by decide
    have d2 : dig3 2 = -1 := by decide
    have w0 : wt3 0 = 2 := by decide
    have w1 : wt3 1 = 1 := by decide
    have w2 : wt3 2 = 1 := by decide
    rw [e00, e01, e10, e11, d0, d1, d2, w0, w1, w2]
    ring

open Classical in
theorem ZnOf_eq_diffWords (f : ℤ[X]) (n : ℕ) :
    ZnOf f n = ∑ d : Fin n → Fin 3,
      if f ∣ ∑ k : Fin n, C (dig3 (d k)) * X ^ (k : ℕ) then ∏ k : Fin n, wt3 (d k) else 0 := by
  rw [ZnOf_eq_WCp, WCp_dig2_eq_dig3]
  unfold WCp
  refine Finset.sum_congr rfl fun d _ => ?_
  simp

/-! ## Monic quartics: the full graph -/

def stepXG (c h : St) : St :=
  (-(c.1 * h.2.2.2), h.1 - c.2.1 * h.2.2.2, h.2.1 - c.2.2.1 * h.2.2.2,
    h.2.2.1 - c.2.2.2 * h.2.2.2)

def stepG (c h : St) (d : ℤ) : St :=
  ((stepXG c h).1 + d, (stepXG c h).2.1, (stepXG c h).2.2.1, (stepXG c h).2.2.2)

theorem step_specG (c h : St) (d : ℤ) :
    X * toPoly h + C d = toPoly (stepG c h d) + quartic c * C h.2.2.2 := by
  simp only [toPoly, stepG, stepXG, quartic, map_add, map_sub, map_mul, map_neg]
  ring

theorem quartic_dvd_toPoly_iff (c s : St) : quartic c ∣ toPoly s ↔ s = 0 := by
  constructor
  · intro h
    by_contra hs
    have hne : toPoly s ≠ 0 := fun h0 => hs ((toPoly_eq_zero_iff s).1 h0)
    have hlt : (toPoly s).natDegree < (quartic c).natDegree := by
      rw [quartic_natDegree]
      exact lt_of_le_of_lt (toPoly_natDegree_le s) (by norm_num)
    exact (quartic_monic c).not_dvd_of_natDegree_lt hne hlt h
  · rintro rfl
    rw [toPoly_zero]
    exact dvd_zero _

def fullWalksG (c : St) : ℕ → St → ℕ
  | 0, s => if s = 0 then 1 else 0
  | n + 1, s => 2 * fullWalksG c n (stepG c s 0) + fullWalksG c n (stepG c s 1)
      + fullWalksG c n (stepG c s (-1))

theorem fullWalksG_zero (c s : St) : fullWalksG c 0 s = if s = 0 then 1 else 0 := rfl

theorem fullWalksG_succ (c : St) (n : ℕ) (s : St) :
    fullWalksG c (n + 1) s
      = 2 * fullWalksG c n (stepG c s 0) + fullWalksG c n (stepG c s 1)
        + fullWalksG c n (stepG c s (-1)) := rfl

theorem WCp_toPoly (c : St) (n : ℕ) :
    ∀ s : St, WCp (quartic c) dig2 (fun _ => 1) n (toPoly s) = fullWalksG c n s := by
  induction n with
  | zero =>
    intro s
    rw [fullWalksG_zero]
    by_cases hs : s = 0
    · rw [if_pos hs]
      exact WCp_zero_pos _ _ _ _ ((quartic_dvd_toPoly_iff c s).2 hs)
    · rw [if_neg hs]
      exact WCp_zero_neg _ _ _ _ (fun h => hs ((quartic_dvd_toPoly_iff c s).1 h))
  | succ n ih =>
    intro s
    have key : ∀ d : ℤ, WCp (quartic c) dig2 (fun _ => 1) n (X * toPoly s + C d)
        = fullWalksG c n (stepG c s d) := by
      intro d
      rw [WCp_congr (quartic c) dig2 (fun _ => 1) n _ _ _ (step_specG c s d)]
      exact ih _
    rw [WCp_succ, Fintype.sum_prod_type, fullWalksG_succ]
    simp only [Fin.sum_univ_two, key, one_mul]
    have e00 : dig2 (0, 0) = 0 := by decide
    have e01 : dig2 (0, 1) = -1 := by decide
    have e10 : dig2 (1, 0) = 1 := by decide
    have e11 : dig2 (1, 1) = 0 := by decide
    rw [e00, e01, e10, e11]
    ring

theorem ZnOf_quartic_eq_fullWalksG (c : St) (n : ℕ) : ZnOf (quartic c) n = fullWalksG c n 0 := by
  rw [ZnOf_eq_WCp, ← WCp_toPoly c n 0, toPoly_zero]

theorem Zn_eq_fullWalksG (n : ℕ) : Zn n = fullWalksG (-1, -1, 1, -1) n 0 := by
  rw [Zn_eq_ZnOf, fPoly_eq_quartic, ZnOf_quartic_eq_fullWalksG]

end CoincidenceCount
