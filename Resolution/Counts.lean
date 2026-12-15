module
public import Resolution.Defs
@[expose] public section
noncomputable section
open Finset
namespace Resolution
theorem scoreRatio {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) :
    retained p q = p*(1-q)/(q*(1-p)) := by
  have hq0 := hp.trans_le hpq
  have hp1 := sub_pos.mpr (hpq.trans_lt hq)
  have hq1 := sub_pos.mpr hq
  have calcInfo (x y : ℝ) (hx : 0 < x) (hx1 : 0 < 1-x) :
      info x y = y^2/(x*(1-x)) := by
    unfold info
    field_simp
    ring
  unfold retained
  rw [calcInfo q _ hq0 hq1, calcInfo p _ hp hp1]
  field_simp
  ring

theorem sandwich {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1/2) :
    p/(2*q) ≤ retained p q ∧ retained p q ≤ p/q := by
  have hq0 := hp.trans_le hpq
  have hp1 : 0 < 1-p := by linarith
  rw [scoreRatio hp hpq (by linarith)]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hp.le hq0.le) (show 0 ≤ 1-2*q+p by linarith)]
  · rw [div_le_div_iff₀ (by positivity) hq0]
    nlinarith [mul_nonneg (mul_nonneg hp.le hq0.le) (sub_nonneg.mpr hpq)]
variable {α : Type*} (s : Finset α) (w : α → ℝ) (b : α → ℤ)
def exactMass : ℝ := ∑ x ∈ s, w x ^ 2
def binMass (j : ℤ) : ℝ := ∑ x ∈ s with b x = j, w x
def coarseMass : ℝ := ∑ j ∈ s.image b, binMass s w b j ^ 2
theorem coarse_upper {K : ℕ} (hk : ∀ j ∈ s.image b, (s.filter (b · = j)).card ≤ K) :
    coarseMass s w b ≤ K * exactMass s w := by
  have h : ∀ x ∈ s, b x ∈ s.image b := fun x hx => mem_image_of_mem b hx
  unfold exactMass coarseMass binMass
  rw [← sum_fiberwise_of_maps_to h (fun x => w x ^ 2), mul_sum]
  refine sum_le_sum fun j hj => sq_sum_le_card_mul_sum_sq.trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk j hj) (by positivity)

theorem coarse_lower (hw : ∑ x ∈ s, w x = 1) :
    1 ≤ (s.image b).card * coarseMass s w b := by
  have h : ∀ x ∈ s, b x ∈ s.image b := fun x hx => mem_image_of_mem b hx
  have ht : ∑ j ∈ s.image b, binMass s w b j = 1 :=
    (sum_fiberwise_of_maps_to h w).trans hw
  have hc := sq_sum_le_card_mul_sum_sq (s := s.image b) (f := binMass s w b)
  rw [ht, one_pow] at hc
  exact hc

theorem coarse_half (hw : ∀ x ∈ s, 0 ≤ w x) (ht : ∑ x ∈ s, w x = 1)
    (hb : ∀ j ∈ s.image b, binMass s w b j ≤ 1/2) :
    coarseMass s w b ≤ 1/2 := by
  have h : ∀ x ∈ s, b x ∈ s.image b := fun x hx => mem_image_of_mem b hx
  calc
    _ ≤ ∑ j ∈ s.image b, binMass s w b j * (1/2) := by
      apply sum_le_sum
      intro j hj
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (hb j hj)
        (sum_nonneg fun x hx => hw x (mem_filter.mp hx).1)
    _ = 1/2 := by rw [← sum_mul]; unfold binMass; rw [sum_fiberwise_of_maps_to h, ht, one_mul]

/-- Values are already in units of one bin. The grid offset is arbitrary. -/
def grid (t x : ℝ) : ℤ := ⌊x-t⌋

theorem packing (S : Finset ℝ) (t : ℝ) {K : ℕ} (hK : 0 < K)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x < y → 1 ≤ (y-x)*K) (j : ℤ) :
    (S.filter (grid t · = j)).card ≤ K := by
  let f : ℝ → ℤ := fun x => ⌊(x-t-j)*K⌋
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  have strict : ∀ x ∈ S, ∀ y ∈ S, x < y → f x ≠ f y := by
    intro x hx y hy hxy he
    have h1 : (f x : ℝ) ≤ (x-t-j)*K := Int.floor_le _
    have h2 : (y-t-j)*K < (f y : ℝ)+1 := Int.lt_floor_add_one _
    rw [he] at h1
    linarith [hsep x hx y hy hxy]
  have hc : (Finset.Ico (0 : ℤ) (K : ℤ)).card = K := by simp
  refine le_trans (card_le_card_of_injOn (t := Finset.Ico (0 : ℤ) (K : ℤ)) f ?_ ?_) hc.le
  · intro x hx
    have hj : ⌊x-t⌋ = j := (mem_filter.mp hx).2
    have hl := Int.floor_le (x-t)
    have hu := Int.lt_floor_add_one (x-t)
    rw [hj] at hl hu
    apply mem_Ico.mpr
    constructor
    · exact Int.floor_nonneg.mpr (mul_nonneg (sub_nonneg.mpr hl) hk.le)
    · apply Int.floor_lt.mpr
      push_cast
      nlinarith [mul_lt_mul_of_pos_right hu hk]
  · intro x hx y hy he
    have hx' := (mem_filter.mp hx).1
    have hy' := (mem_filter.mp hy).1
    rcases lt_trichotomy x y with h|h|h
    · exact (strict x hx' y hy' h he).elim
    · exact h
    · exact (strict y hy' x hx' h he.symm).elim

theorem bins_cover (S : Finset ℝ) (t A : ℝ) (hA : 1 ≤ A)
    (hr : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 7*(A-1)) :
    ((S.image (grid t)).card : ℝ) ≤ 7*A := by
  let a := ⌊-t⌋
  let b := ⌊7*(A-1)-t⌋
  have hab : a ≤ b := Int.floor_mono (by linarith : -t ≤ 7*(A-1)-t)
  have hsub : S.image (grid t) ⊆ Finset.Icc a b := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨hl,hu⟩ := hr x hx
    exact mem_Icc.mpr ⟨Int.floor_mono (by linarith : -t ≤ x-t),
      Int.floor_mono (by linarith : x-t ≤ 7*(A-1)-t)⟩
  have hc : ((S.image (grid t)).card : ℝ) ≤ ((Finset.Icc a b).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  refine hc.trans ?_
  rw [Int.card_Icc, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega : 0 ≤ b+1-a)]
  push_cast
  have h1 : (b : ℝ) ≤ 7*(A-1)-t := Int.floor_le _
  have h2 : -t < (a : ℝ)+1 := Int.lt_floor_add_one _
  linarith
def mass (n : ℕ) (_ : Word n) : ℝ := 1 / 2^n
theorem mass_one (n : ℕ) : ∑ u, mass n u = 1 := by
  simp [mass, Word]

variable {n : ℕ}

/-- Collision probability of the image, summing over distinct values. -/
theorem pair_eq {B : Type} [DecidableEq B] (f : Word n → B) :
    (Nat.card {e : Word n × Word n // f e.1 = f e.2} : ℝ) / 4^n =
      ∑ j ∈ univ.image f, (∑ u ∈ univ with f u = j, mass n u)^2 := by
  let pairs := univ.filter (fun e : Word n × Word n => f e.1 = f e.2)
  have hit : ∀ e ∈ pairs, f e.1 ∈ univ.image f :=
    fun e _ => mem_image_of_mem f (mem_univ e.1)
  have split : ∀ j, (pairs.filter fun e => f e.1 = j) =
      (univ.filter (f · = j)) ×ˢ (univ.filter (f · = j)) := by
    intro j
    ext e
    simp only [pairs, mem_filter, mem_univ, true_and, mem_product]
    exact ⟨fun ⟨h1,h2⟩ => ⟨h2,h1.symm.trans h2⟩, fun ⟨h1,h2⟩ => ⟨h1.trans h2.symm,h1⟩⟩
  have hsum := sum_fiberwise_of_maps_to hit (fun _ => (1:ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, split, card_product, Nat.cast_mul] at hsum
  have hc : Nat.card {e : Word n × Word n // f e.1 = f e.2} = pairs.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hc, ← hsum, Finset.sum_div]
  apply sum_congr rfl
  intro j _
  unfold mass
  rw [sum_const, nsmul_eq_mul, mul_pow, div_pow, one_pow, ← pow_mul, mul_comm n 2, pow_mul]
  norm_num
  ring

theorem val_succ (β : ℝ) (u : Word (n+1)) :
    value β u = β * ((u 0).val + value β (fun i : Fin n => u i.succ)) := by
  unfold value
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, mul_sum]
  congr 2
  apply sum_congr rfl
  intro i _
  ring

theorem same_cell {x y t : ℝ} (h : grid t x = grid t y) : y - x < 1 := by
  have h₁ := Int.floor_le (x-t)
  have h₂ := Int.lt_floor_add_one (y-t)
  unfold grid at h
  rw [h] at h₁
  linarith

theorem cell_half (β : ℝ) (hβ : 1 < β) (m : ℕ) (hm : 0 < m) (t : ℝ)
    (j : ℤ) : binMass univ (mass (n+1)) (label β m t) j ≤ 1/2 := by
  let s := univ.filter (fun u : Word (n+1) => label β m t u = j)
  have hi : Set.InjOn (fun u : Word (n+1) => fun i : Fin n => u i.succ) ↑s := by
    intro u hu v hv huv
    have he := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    have ha := same_cell (x := m * value β u) (y := m * value β v) (t := t) he
    have hb := same_cell (x := m * value β v) (y := m * value β u) (t := t) he.symm
    have hmc : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    have hlarge := one_le_mul_of_one_le_of_one_le hmc hβ.le
    change (fun i : Fin n => u i.succ) = (fun i => v i.succ) at huv
    rw [val_succ, val_succ, huv] at ha hb
    funext i
    cases i using Fin.cases with
    | succ i => exact congrFun huv i
    | zero =>
      have h₀ : u 0 = 0 ∨ u 0 = 1 := by omega
      have h₁ : v 0 = 0 ∨ v 0 = 1 := by omega
      rcases h₀ with h₀|h₀ <;> rcases h₁ with h₁|h₁ <;>
        simp [h₀,h₁] at ha hb ⊢ <;> linarith
  have hcard : s.card ≤ 2^n := by
    have ha := card_le_card_of_injOn (t := univ) _ (fun _ _ => mem_univ _) hi
    simpa [Word] using ha
  change (∑ u ∈ s, mass (n+1) u) ≤ _
  simp only [mass, sum_const, nsmul_eq_mul, pow_succ]
  have hn : (s.card : ℝ) ≤ 2^n := by exact_mod_cast hcard
  field_simp
  linarith

theorem basics (β : ℝ) (hβ : 1 < β) (hn : 0 < n) (m : ℕ) (hm : 0 < m) (t : ℝ) :
    0 < exactP β n ∧ exactP β n ≤ seenP β n m t ∧ seenP β n m t ≤ 1/2 := by
  refine ⟨?_,?_,?_⟩
  · unfold exactP
    apply div_pos _ (by positivity)
    apply Nat.cast_pos.mpr
    apply Nat.card_pos_iff.mpr
    exact ⟨⟨⟨(0,0),rfl⟩⟩,by infer_instance⟩
  · unfold exactP seenP
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    refine Nat.card_le_card_of_injective (fun e => ⟨e.val, ?_⟩) ?_
    · exact congrArg (fun a : ℝ => ⌊(m : ℝ)*a-t⌋) e.property
    · intro a a' he
      have h := congrArg (fun v : {e : Word n × Word n // label β m t e.1 = label β m t e.2} => v.val) he
      exact Subtype.ext h
  · cases n with
    | zero => omega
    | succ n =>
      unfold seenP
      rw [pair_eq (label β m t)]
      exact coarse_half univ (mass (n+1)) (label β m t) (fun _ _ => by unfold mass; positivity)
        (mass_one _) (fun j _ => cell_half β hβ m hm t j)

def spaced (β : ℝ) (K : ℕ) : Prop :=
  ∀ {n : ℕ} (u v : Word n), value β u < value β v → 1 ≤ (value β v - value β u)*K

theorem grouped (f : Word n → ℝ) (g : ℝ → ℤ) :
    coarseMass univ (mass n) (fun u => g (f u)) =
    coarseMass (univ.image f) (fun x => ∑ u ∈ univ with f u = x, mass n u) g := by
  unfold coarseMass binMass
  rw [image_image]
  apply sum_congr rfl
  intro j _
  congr 1
  rw [sum_filter, sum_filter]
  have hit : ∀ u ∈ univ, f u ∈ univ.image f := fun u h => mem_image_of_mem f h
  rw [← sum_fiberwise_of_maps_to hit (fun u => if g (f u) = j then mass n u else 0)]
  apply sum_congr rfl
  intro x _
  rw [ite_sum_zero]
  exact sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2]

theorem spacing_bound (β : ℝ) (K : ℕ) (hK : 0 < K) (hs : spaced β K)
    (n m : ℕ) (hm : 0 < m) (t : ℝ) : seenP β n m t ≤ K * exactP β n := by
  let f := fun u : Word n => (m:ℝ) * value β u
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have he : exactP β n = (Nat.card {e : Word n × Word n // f e.1 = f e.2} : ℝ)/4^n := by
    simp [exactP, f, hm0.ne']
  have hsep : ∀ x ∈ univ.image f, ∀ y ∈ univ.image f, x < y → 1 ≤ (y-x)*K := by
    intro x hx y hy hxy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    dsimp [f] at *
    rw [← mul_sub, mul_assoc]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
      (hs u v ((mul_lt_mul_iff_right₀ hm0).mp hxy))
  unfold seenP
  rw [he, pair_eq f, pair_eq (label β m t)]
  change coarseMass univ (mass n) (fun u => grid t (f u)) ≤ _
  rw [grouped]
  exact coarse_upper (univ.image f) _ (grid t) (fun j _ => packing _ t hK hsep j)

theorem resolve (β : ℝ) (K : ℕ) (hβ : 1 < β) (hK : 0 < K) (hs : spaced β K)
    (hw : 1 < K → ∃ n : ℕ, ∃ u v : Word n, 0 < value β u - value β v ∧
      (K - 1 : ℝ) * (value β u - value β v) < 1) : Resolves β K := by
  refine ⟨?_, hw⟩
  intro n m hn hm t
  obtain ⟨hp,hpq,hq⟩ := basics β hβ hn m hm t
  have hbd := spacing_bound β K hK hs n m hm t
  refine ⟨hp,hpq,hq,hbd,?_,?_⟩
  · rw [scoreRatio hp hpq (by linarith)]
    have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
    have hq0 := hp.trans_le hpq
    rw [div_le_div_iff₀ (by linarith) (mul_pos hq0 (by linarith))]
    nlinarith [mul_nonneg (sub_nonneg.mpr hbd) (show 0 ≤ 1-seenP β n m t by linarith),
      mul_le_mul_of_nonneg_left hpq (by linarith : 0 ≤ 1-2*seenP β n m t)]
  · intro hkm u v
    have sep : ∀ a b : Word n, value β a < value β b → label β m t a ≠ label β m t b := by
      intro a b hab he
      have hl := same_cell (x := m * value β a) (y := m * value β b) (t := t) he
      have hmul := mul_le_mul_of_nonneg_left (show (K:ℝ) ≤ m by exact_mod_cast hkm) (sub_nonneg.mpr hab.le)
      linarith [hs a b hab]
    exact ⟨fun h => le_antisymm (le_of_not_gt (fun e => sep v u e h.symm))
      (le_of_not_gt (fun e => sep u v e h)), fun h => by unfold label; rw [h]⟩
end Resolution
