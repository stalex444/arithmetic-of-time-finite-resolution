module
public import Resolution.Counts
public import Resolution.Irred
public import CoincidenceCount.Defs
@[expose] public section
open CoincidenceCount Polynomial Finset
noncomputable section
namespace Resolution

/-- Divisibility counts exactly the coincidences of the real word values. -/
theorem count_identity (f : ℤ[X]) (β : ℝ) (hp : 0 < β) (hm : f.Monic)
    (hi : Irreducible f) (hz : aeval β f = 0) (n : ℕ) :
    exactP β n = (ZnOf f n : ℝ)/4^n := by
  have hint : IsIntegral ℤ β := ⟨_,hm,hz⟩
  have hd : f ∣ minpoly ℤ β :=
    (minpoly.irreducible hint).dvd_symm hi (minpoly.isIntegrallyClosed_dvd hint hz)
  have he : (fun e : Word n × Word n => value β e.1 = value β e.2) =
      (fun e : Word n × Word n => f ∣
        ∑ i : Fin n, C (((e.1 i : ℕ) : ℤ) - ((e.2 i : ℕ) : ℤ)) * X ^ i.val) := by
    funext e
    apply propext
    constructor
    · intro h
      apply dvd_trans hd
      apply minpoly.isIntegrallyClosed_dvd hint
      simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, map_sub,
        algebraMap.coe_natCast, sub_mul, sum_sub_distrib, sub_eq_zero]
      exact mul_left_cancel₀ hp.ne' h
    · intro h
      have hu := aeval_eq_zero_of_dvd_aeval_eq_zero (x := β) h hz
      simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, map_sub,
        algebraMap.coe_natCast, sub_mul, sum_sub_distrib, sub_eq_zero] at hu
      exact congrArg (β * ·) hu
  unfold exactP ZnOf
  rw [he]

theorem word_range (Q : ℝ) (hQ : 0 < Q) (hb : 7 ≤ 6*Q) {n : ℕ} (u : Word n) :
    0 ≤ value Q u ∧ value Q u ≤ 7*(Q^n-1) := by
  unfold value
  refine ⟨by positivity, ?_⟩
  have hg : (∑ i : Fin n, Q^i.val)*(Q-1) = Q^n-1 := by
    simpa only [Fin.sum_univ_eq_sum_range] using geom_sum_mul Q n
  calc
    _ ≤ Q * ∑ i : Fin n, Q^i.val := by
      apply mul_le_mul_of_nonneg_left _ hQ.le
      apply sum_le_sum
      intro i hi
      have hu : ((u i).val : ℝ) ≤ 1 := by exact_mod_cast (show (u i).val ≤ 1 by omega)
      exact mul_le_of_le_one_left (by positivity) hu
    _ ≤ _ := by
      rw [← hg]
      have hm := mul_le_mul_of_nonneg_right (show Q ≤ 7*(Q-1) by linarith)
        (show 0 ≤ ∑ i : Fin n, Q^i.val by positivity)
      linarith

/-- There are at most 7mβⁿ occupied cells. Thus their squared probabilities
    sum to at least 1/(7mβⁿ) independently of the offset. -/
theorem observed_lower (β : ℝ) (hb : 7 ≤ 6*β) (n m : ℕ) (hm : 0 < m) (t : ℝ) :
    1 ≤ 7 * (m*β^n) * seenP β n m t := by
  have hβ : 1 < β := by linarith
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  let v : Word n → ℝ := fun u => (m : ℝ) * value β u
  have h1 := coarse_lower univ (mass n) (grid t ∘ v) (mass_one n)
  have h2 := bins_cover (univ.image v) t (m*β^n)
    (one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hβ.le)) (by
      intro x hx
      obtain ⟨u,_,rfl⟩ := mem_image.mp hx
      obtain ⟨hl,hu⟩ := word_range β (by linarith) hb u
      dsimp [v]
      exact ⟨by positivity, by linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg m)]⟩)
  rw [image_image] at h2
  unfold seenP
  rw [pair_eq (label β m t)]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (by unfold coarseMass; positivity))

theorem decay (β : ℝ) (hb : 7 ≤ 6*β) (r : ℝ)
    (h : ∀ n, β^n * exactP β n ≤ r^n) : Fades β r := by
  intro n m hn hm t
  obtain ⟨hp,hpq,hq⟩ := basics β (by linarith) hn m hm t
  have hf := observed_lower β hb n m hm t
  have hq0 := hp.trans_le hpq
  have hs : exactP β n / seenP β n m t ≤ 7*m*r^n := by
    rw [div_le_iff₀ hq0]
    calc
      _ ≤ (7 * (m*β^n) * seenP β n m t) * exactP β n := le_mul_of_one_le_left hp.le hf
      _ = 7*m*(β^n * exactP β n)*seenP β n m t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h n) (by positivity)) hq0.le
  exact ⟨hp,hpq,hq,hs,(sandwich hp hpq hq).2.trans hs⟩

theorem via_count (f : ℤ[X]) (β r : ℝ) (p q : ℕ) (hb : 7 ≤ 6*β)
    (hm : f.Monic) (hi : Irreducible f) (hz : aeval β f = 0)
    (hq : 0 < q) (hw : ∀ n, q^n * ZnOf f n ≤ p^n) (hr : (p:ℝ)/q*(β/4) ≤ r) :
    Fades β r := by
  have hβ : 0 < β := by linarith
  apply decay β hb
  intro n
  rw [count_identity f β hβ hm hi hz]
  have hbound : (ZnOf f n : ℝ) ≤ ((p:ℝ)/q)^n := by
    rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast hw n
  calc
    _ = (ZnOf f n : ℝ)*(β/4)^n := by rw [div_pow]; ring
    _ ≤ ((p:ℝ)/q)^n * (β/4)^n := mul_le_mul_of_nonneg_right hbound (by positivity)
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hr n

end Resolution
