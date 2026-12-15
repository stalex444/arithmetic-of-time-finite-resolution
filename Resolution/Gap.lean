module
public import Resolution.Counts
public import CoincidenceCount.Gen.Tree
public import CoincidenceCount.Gen.Fires
@[expose] public section
open CoincidenceCount
namespace Resolution.Gap

/-- The polynomial is represented by at most four integer coefficients.
    P forgets unused coordinates for smaller degrees. -/
structure Machine where
  P : St → St
  next : St → ℤ → St

def Valid (a : Machine) (r : ℝ) : Prop :=
  a.P 0 = 0 ∧ ∀ s d, evR r (a.P (a.next s d)) = r * evR r (a.P s) + d

def oneSt : St := (1,0,0,0)

def wide (t : RealTest) (K : ℕ) (s : St) : Bool :=
  decide (t.M^2 ≤ t.L1 * t.lo s * (K:ℤ))

def enough (a : Machine) (t : RealTest) (K : ℕ) (s : St) : Bool :=
  decide (a.P s = 0) || wide t K (a.P s) || wide t K (-(a.P s)) ||
  decide (a.P (a.next s 0) = oneSt) || decide (a.P (a.next s 0) = -oneSt)

def good (a : Machine) (t : RealTest) (tree : STree) (s : St) : Bool :=
  tree.has s || t.check (a.P s)

def check (a : Machine) (t : RealTest) (K : ℕ) (tree : STree) : Bool :=
  tree.has 0 && tree.all fun s => enough a t K s && good a t tree (a.next s 0)
    && good a t tree (a.next s 1) && good a t tree (a.next s (-1))

variable {a : Machine} {t : RealTest} {K : ℕ} {r : ℝ} {tree : STree}

theorem wide_ok (hr : 1 < r) (h : t.Encl r) (hL : 0 < (t.L1:ℝ)) (s : St) (hw : wide t K s = true) :
    1 ≤ r * evR r s * K := by
  have hM := h.hM
  unfold wide at hw
  have hw' : (t.M:ℝ)^2 ≤ t.L1 * (t.lo s:ℝ) * K := by exact_mod_cast of_decide_eq_true hw
  have hlo : 0 < (t.lo s:ℝ) := pos_of_mul_pos_right
    (pos_of_mul_pos_left ((sq_pos_of_pos hM).trans_le hw') (Nat.cast_nonneg _)) hL.le
  have hmul := mul_le_mul h.h1l (t.lo_le r h s) hlo.le (by nlinarith)
  have hfin := hw'.trans (mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg K))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hM)
  linarith

theorem enough_ok (hv : Valid a r) (hr : 1 < r) (h : t.Encl r) (hL : 0 < (t.L1:ℝ))
    (hk : 0 < K) (s : St) (he : enough a t K s = true) (hp : 0 < r * evR r (a.P s)) :
    1 ≤ r * evR r (a.P s) * K := by
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  simp only [enough, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with (((hz|hw)|hw)|h1)|hne
  · norm_num [hz, evR] at hp
  · exact wide_ok hr h hL _ hw
  · have hneg := wide_ok hr h hL _ hw
    rw [evR_neg] at hneg
    nlinarith
  · have e := hv.2 s 0
    rw [h1] at e
    rw [show evR r oneSt = 1 by norm_num [evR, oneSt], Int.cast_zero, add_zero] at e
    rw [← e]
    simpa using hk'
  · have e := hv.2 s 0
    rw [hne, evR_neg] at e
    rw [show evR r oneSt = 1 by norm_num [evR, oneSt], Int.cast_zero, add_zero] at e
    linarith

/-- Unscaled word difference in the order suited to Horner's rule. -/
noncomputable def raw {n : ℕ} (r : ℝ) (u v : Word n) : ℝ :=
  (∑ i : Fin n, (u i).val * r ^ i.val) - ∑ i : Fin n, (v i).val * r ^ i.val

def digit {n : ℕ} (u v : Word (n+1)) : ℤ := ((u 0).val:ℤ) - (v 0).val

def tail {n : ℕ} (u : Word (n+1)) : Word n := fun i => u i.succ

theorem raw_succ {n : ℕ} (u v : Word (n+1)) :
    raw r u v = r * raw r (tail u) (tail v) + digit u v := by
  unfold raw tail digit
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i : Fin (n+1) => (v i).val * r ^ i.val)]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc, ← Finset.sum_mul]
  push_cast
  ring

def state (a : Machine) : {n : ℕ} → Word n → Word n → St
  | 0, _, _ => 0
  | _+1, u, v => a.next (state a (tail u) (tail v)) (digit u v)

theorem state_eq (hv : Valid a r) {n : ℕ} (u v : Word n) :
    raw r u v = evR r (a.P (state a u v)) := by
  induction n with
  | zero => simp [raw,state,hv.1,evR]
  | succ n ih => rw [raw_succ, state, hv.2, ih]

theorem certificate (hv : Valid a r) (hr : 1 < r) (h : t.Encl r) (hL : 0 < (t.L1:ℝ))
    (hk : 0 < K) (hc : check a t K tree = true) : spaced r K := by
  simp only [check, Bool.and_eq_true] at hc
  have step := STree.all_of_mem _ tree hc.2
  have reach : ∀ {n : ℕ} (u v : Word n),
      STree.Mem (state a u v) tree ∨ 1 < (r-1) * |raw r u v| := by
    intro n u v
    induction n with
    | zero => exact .inl (STree.mem_of_has _ _ hc.1)
    | succ n ih =>
      have hd : digit u v = 0 ∨ digit u v = 1 ∨ digit u v = -1 := by unfold digit; omega
      rcases ih (tail u) (tail v) with hmem | hbig
      · have hs := step _ hmem
        simp only [Bool.and_eq_true] at hs
        have hg : good a t tree (state a u v) = true := by
          rw [state]
          rcases hd with hd|hd|hd <;> rw [hd]
          · exact hs.1.1.2
          · exact hs.1.2
          · exact hs.2
        unfold good at hg
        rcases Bool.or_eq_true_iff.mp hg with hx|hx
        · exact .inl (STree.mem_of_has _ _ hx)
        · right
          have out := t.check_sound r h _ hx
          unfold Ear at out
          rw [abs_of_pos (by linarith : 0 < r)] at out
          rw [state_eq hv]
          exact out
      · right
        rw [raw_succ]
        have hd' : |(digit u v:ℝ)| ≤ 1 := by rcases hd with he|he|he <;> rw [he] <;> norm_num
        have hg := abs_sub_abs_le_abs_sub (r * raw r (tail u) (tail v)) (-(digit u v:ℝ))
        rw [abs_mul, abs_of_pos (by linarith : 0 < r), abs_neg, sub_neg_eq_add] at hg
        have hl : |raw r (tail u) (tail v)| ≤ |r * raw r (tail u) (tail v) + digit u v| := by nlinarith
        exact hbig.trans_le (mul_le_mul_of_nonneg_left hl (by linarith))
  intro n u v huv
  have he : value r v - value r u = r * raw r v u := by unfold raw value; ring
  rw [he]
  have hp := sub_pos.mpr huv
  rw [he] at hp
  rcases reach v u with hmem|hbig
  · have hs := step _ hmem
    simp only [Bool.and_eq_true] at hs
    rw [state_eq hv] at hp ⊢
    exact enough_ok hv hr h hL hk _ hs.1.1.1 hp
  · rw [abs_of_pos (pos_of_mul_pos_right hp (by linarith))] at hbig
    exact one_le_mul_of_one_le_of_one_le (by nlinarith [pos_of_mul_pos_right hp (by linarith)]) (by exact_mod_cast hk)

/-- A pair of words certifies that K−1 does not suffice. -/
theorem witness (hv : Valid a r) (hr : 1 < r) (h : t.Encl r)
    {n : ℕ} (u v : Word n) (s : St) (hs : a.P (state a u v) = s)
    (hp : 0 < t.lo s) (hu : (K-1 : ℤ)*t.U1*(-t.lo (-s)) < t.M^2) (hk : 1 < K) :
    0 < value r u - value r v ∧ (K-1:ℝ)*(value r u - value r v) < 1 := by
  have he : value r u - value r v = r * evR r s := by
    rw [← hs, ← state_eq hv]; unfold raw value; ring
  rw [he]
  have hl := t.lo_le r h s
  have hl0 : (0:ℝ) < t.lo s := by exact_mod_cast hp
  have hx := pos_of_mul_pos_right (hl0.trans_le hl) h.hM.le
  have hr0 : 0 < r := by linarith
  refine ⟨mul_pos hr0 hx, ?_⟩
  have hj := t.lo_le r h (-s)
  rw [evR_neg] at hj
  have hb := mul_le_mul h.h1u
    (show (t.M:ℝ) * evR r s ≤ -(t.lo (-s):ℝ) by linarith)
    (mul_pos h.hM hx).le ((mul_pos h.hM hr0).le.trans h.h1u)
  have hk' : (1:ℝ) < K := by exact_mod_cast hk
  have hu' : (K-1:ℝ)*t.U1*(-(t.lo (-s):ℝ)) < (t.M:ℝ)^2 := by exact_mod_cast hu
  apply lt_of_mul_lt_mul_left _ (sq_pos_of_pos h.hM).le
  linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hk'.le)]
end Resolution.Gap
