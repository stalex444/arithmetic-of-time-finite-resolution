module
public import Resolution.S5
@[expose] public section
open CoincidenceCount Resolution.Gap Resolution.S5
namespace Resolution

def shortSt : St := (4,1,-3,0)
def lowerTest (s : St) : Bool :=
  enough machine test 12 s || decide (machine.P s = shortSt) || decide (machine.P s = -shortSt)
set_option maxHeartbeats 0 in
theorem checked_lower : states.all lowerTest = true := by decide +kernel

theorem exact_unit (r : ℝ) (hf : r^3-r-1=0) :
    r * evR r shortSt * r^9 = 1 := by
  norm_num [shortSt, evR]
  linear_combination (-3*r^9+r^8+r^7-2*r^6+2*r^5-r^4+r^2-r+1) * hf

theorem reachable {a : Machine} {r : ℝ} {t : RealTest} {tree : STree}
    (hv : Valid a r) (hr : 1 < r) (h : t.Encl r) (hc : Gap.check a t 13 tree = true) :
    ∀ {n : ℕ} (u v : Word n),
      STree.Mem (state a u v) tree ∨ 1 < (r-1) * |raw r u v| := by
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
  exact @reach

set_option maxHeartbeats 1500000 in
theorem all_lower (r : ℝ) (hp0 : 0 < r) (hf : r^3-r-1=0) {n : ℕ}
    (v u : Word n) (huv : value r u < value r v) :
    1 ≤ (value r v - value r u)*r^9 := by
  let a := machine
  let t := test
  let tree := states
  have hc : Gap.check a t 13 tree = true := S5.checked
  have hv : Valid a r := S5.valid r hf
  obtain ⟨hl,hu⟩ := S5.pos_root_bracket r hp0 hf
  have hr : 1 < r := by linarith
  have h : t.Encl r := RealTest.encl_of_pos test (by decide +kernel) r
    (by norm_num [test]; exact hl) (by norm_num [test]; exact hu)
  have hL : 0 < (t.L1:ℝ) := by norm_num [t,test]
  have hg : (12:ℝ) ≤ r^9 := by
    have hj := pow_le_pow_left₀ (show (0:ℝ) ≤ 132/100 by norm_num)
      (show (132:ℝ)/100 ≤ r by linarith) 9
    norm_num at hj
    linarith
  have reach := @reachable a r t tree hv hr h hc
  have he : value r v - value r u = r * raw r v u := by unfold raw value; ring
  rw [he]
  have hp := sub_pos.mpr huv
  rw [he] at hp
  rcases reach v u with hmem|hbig
  · have hs := STree.all_of_mem lowerTest states checked_lower _ hmem
    simp only [lowerTest,Bool.or_eq_true,decide_eq_true_eq] at hs
    rw [state_eq hv] at hp ⊢
    rcases hs with (hs | hs) | hs
    · have hk := enough_ok hv hr h hL (K:=12) (by decide) _ hs hp
      norm_num at hk
      exact hk.trans (mul_le_mul_of_nonneg_left hg hp.le)
    · change a.P (state a v u) = shortSt at hs
      rw [hs]
      exact (exact_unit r hf).ge
    · change a.P (state a v u) = -shortSt at hs
      rw [hs,evR_neg,mul_neg] at hp
      have hh := mul_neg_of_neg_of_pos (neg_pos.mp hp) (pow_pos hp0 9)
      linarith [exact_unit r hf]
  · rw [abs_of_pos (pos_of_mul_pos_right hp hp0.le)] at hbig
    exact one_le_mul_of_one_le_of_one_le (by nlinarith [pos_of_mul_pos_right hp hp0.le]) (by linarith)

theorem equality17 (x : ℝ) (hf : x^3-x-1=0) :
    ∃ u v : Word 17, (value x u - value x v)*x^9 = 1 := by
  let u : Word 17 := ![1,0,0,1,0,1,1,0,1,0,0,1,0,1,0,0,1]
  let v : Word 17 := ![0,0,1,0,1,0,0,1,0,1,0,0,1,0,1,1,0]
  have hv : machine.P (state machine u v) = shortSt := by unfold u v; decide +kernel
  refine ⟨u,v,?_⟩
  have he : value x u - value x v = x * raw x u v := by unfold raw value; ring
  rw [he,state_eq (S5.valid x hf),hv]
  exact exact_unit x hf

theorem cubic_exact_gap (x : ℝ) (hx : 0 < x) (hf : x^3-x-1=0) :
    (∀ n : ℕ, ∀ u v : Word n, value x v < value x u →
        1 ≤ (value x u - value x v)*x^9) ∧
    (∀ n : ℕ, 17 ≤ n → ∃ u v : Word n, (value x u - value x v)*x^9 = 1) := by
  refine ⟨fun _ u v => all_lower x hx hf u v,?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact equality17 x hf
  | succ n hn ih =>
    obtain ⟨u,v,huv⟩ := ih
    let extend (w : Word n) : Word (n+1) := Fin.lastCases 0 w
    have he (w : Word n) : value x (extend w) = value x w := by
      unfold value
      rw [Fin.sum_univ_castSucc]
      simp [extend]
    exact ⟨extend u,extend v,by rw [he,he,huv]⟩
end Resolution
