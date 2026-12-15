module
public import Resolution.Counts
@[expose] public section
namespace Resolution

theorem reading_step (β : ℝ) (hb : 0 < β) {n : ℕ} (u : Word (n+1)) :
    value β u / β^(n+1) =
      (value β (fun i : Fin n => u i.castSucc) / β^n) / β + (u (Fin.last n)).val := by
  unfold value
  rw [Fin.sum_univ_castSucc, pow_succ]
  simp only [Fin.val_last, Fin.val_castSucc]
  field_simp

theorem cubic_alias (x : ℝ) (hx : x^3 - x - 1 = 0) :
    ∃ u v : Word 4, u ≠ v ∧ value x u = value x v := by
  refine ⟨![0,0,0,1], ![1,1,0,0], by decide, ?_⟩
  norm_num [value,Fin.sum_univ_four]
  left
  linarith

theorem threshold {x : ℝ} {K : ℕ} (h : Resolves x K) (m : ℕ) (hm : 0 < m) :
    (∀ n : ℕ, 0 < n → ∀ (t : ℝ) (u v : Word n),
      label x m t u = label x m t v ↔ value x u = value x v) ↔ K ≤ m := by
  refine ⟨fun hv => ?_,fun he n hn t => (h.1 n m hn hm t).2.2.2.2.2 he⟩
  by_contra! hlt
  obtain ⟨n,u,v,hg,hb⟩ := h.2 (by omega)
  have hn : 0 < n := by
    by_contra! hn
    have he : n = 0 := by omega
    subst n
    simp [value] at hg
  have hc : (m:ℝ) ≤ (K:ℝ)-1 := by
    have hp : (m:ℝ)+1 ≤ (K:ℝ) := by exact_mod_cast hlt
    linarith
  have hf := (mul_le_mul_of_nonneg_right hc hg.le).trans_lt hb
  apply (sub_pos.mp hg).ne'
  apply (hv n hn (m * value x v) u v).mp
  unfold label
  rw [sub_self, Int.floor_zero, Int.floor_eq_zero_iff, Set.mem_Ico, ← mul_sub]
  exact ⟨by positivity, hf⟩
end Resolution
