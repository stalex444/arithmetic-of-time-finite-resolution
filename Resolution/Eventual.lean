module
public import Resolution.Defs
@[expose] public section
open Filter Topology
namespace Resolution

theorem eventually_false {β r : ℝ} (h : Fades β r) (h0 : 0 ≤ r) (h1 : r < 1)
    (m : ℕ) (hm : 0 < m) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ, ∃ u v : Word n,
      label β m t u = label β m t v ∧ value β u ≠ value β v := by
  have ht : Tendsto (fun n : ℕ => (7:ℝ)*m*r^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul ((7:ℝ)*m)
  apply eventually_atTop.1
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)), eventually_gt_atTop 0]
    with n hb hn
  intro t
  by_contra! he
  have ee : (fun w : Word n × Word n => label β m t w.1 = label β m t w.2) =
      (fun w : Word n × Word n => value β w.1 = value β w.2) := by
    funext w
    apply propext
    exact ⟨he w.1 w.2,fun e => by unfold label; rw [e]⟩
  have heq : seenP β n m t = exactP β n := by
    unfold exactP seenP
    rw [ee]
  obtain ⟨hp,_,_,hu,_⟩ := h n m hn hm t
  rw [heq, div_self hp.ne'] at hu
  exact (not_lt_of_ge hu) hb

end Resolution
