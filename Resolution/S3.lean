module
public import Resolution.Gap
@[expose] public section
open CoincidenceCount
namespace Resolution.S3
-- The two rational bounds are excerpted from the prior MIT entry,
-- CoincidenceCount/Rows/Pisot3.lean (pinned in ORIGINS.md).
section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem root_ge (β : K) (hβ : 0 < β) (hroot : β ^ 4 - β ^ 3 - β ^ 2 - β - 1 = 0) : (19275619754 : K) ≤ 10000000000 * β := by
  by_contra hcon
  have hlt : (10000000000 : K) * β < 19275619754 := not_le.mp hcon
  obtain ⟨p, hp⟩ : ∃ p : K, p = 19275619754 / 10000000000 := ⟨_, rfl⟩
  have hpβ : β < p := by
    rw [hp, lt_div_iff₀ (by norm_num)]
    linarith
  have hp0 : 0 < p := lt_trans hβ hpβ
  have hS : 0 < p ^ 3 + β * p ^ 2 + β ^ 2 * p + β ^ 3 + β * p ^ 3 + β ^ 2 * p ^ 2 + β ^ 3 * p + β ^ 2 * p ^ 3 + β ^ 3 * p ^ 2 + β ^ 3 * p ^ 3 := by positivity
  have hF : p ^ 4 - p ^ 3 - p ^ 2 - p - 1 < 0 := by
    rw [hp]
    norm_num
  have key : (p - β) * (p ^ 3 + β * p ^ 2 + β ^ 2 * p + β ^ 3 + β * p ^ 3 + β ^ 2 * p ^ 2 + β ^ 3 * p + β ^ 2 * p ^ 3 + β ^ 3 * p ^ 2 + β ^ 3 * p ^ 3) = β ^ 4 * (p ^ 4 - p ^ 3 - p ^ 2 - p - 1) := by
    linear_combination (-(p ^ 4)) * hroot
  have h1 : 0 < (p - β) * (p ^ 3 + β * p ^ 2 + β ^ 2 * p + β ^ 3 + β * p ^ 3 + β ^ 2 * p ^ 2 + β ^ 3 * p + β ^ 2 * p ^ 3 + β ^ 3 * p ^ 2 + β ^ 3 * p ^ 3) := mul_pos (sub_pos.2 hpβ) hS
  have h2 : β ^ 4 * (p ^ 4 - p ^ 3 - p ^ 2 - p - 1) < 0 := mul_neg_of_pos_of_neg (pow_pos hβ 4) hF
  linarith

/-- Every positive root is at most `19275619755/10000000000` (`f` is positive there). -/
theorem root_le (β : K) (hβ : 0 < β) (hroot : β ^ 4 - β ^ 3 - β ^ 2 - β - 1 = 0) : 10000000000 * β ≤ (19275619755 : K) := by
  by_contra hcon
  have hlt : (19275619755 : K) < 10000000000 * β := not_le.mp hcon
  obtain ⟨p, hp⟩ : ∃ p : K, p = 19275619755 / 10000000000 := ⟨_, rfl⟩
  have hpβ : p < β := by
    rw [hp, div_lt_iff₀ (by norm_num)]
    linarith
  have hp0 : 0 < p := by
    rw [hp]
    norm_num
  have hS : 0 < β ^ 3 + p * β ^ 2 + p ^ 2 * β + p ^ 3 + p * β ^ 3 + p ^ 2 * β ^ 2 + p ^ 3 * β + p ^ 2 * β ^ 3 + p ^ 3 * β ^ 2 + p ^ 3 * β ^ 3 := by positivity
  have hF : 0 < p ^ 4 - p ^ 3 - p ^ 2 - p - 1 := by
    rw [hp]
    norm_num
  have key : (β - p) * (β ^ 3 + p * β ^ 2 + p ^ 2 * β + p ^ 3 + p * β ^ 3 + p ^ 2 * β ^ 2 + p ^ 3 * β + p ^ 2 * β ^ 3 + p ^ 3 * β ^ 2 + p ^ 3 * β ^ 3) = -(β ^ 4 * (p ^ 4 - p ^ 3 - p ^ 2 - p - 1)) := by
    linear_combination (p ^ 4) * hroot
  have h1 : 0 < (β - p) * (β ^ 3 + p * β ^ 2 + p ^ 2 * β + p ^ 3 + p * β ^ 3 + p ^ 2 * β ^ 2 + p ^ 3 * β + p ^ 2 * β ^ 3 + p ^ 3 * β ^ 2 + p ^ 3 * β ^ 3) := mul_pos (sub_pos.2 hpβ) hS
  have h2 : 0 < β ^ 4 * (p ^ 4 - p ^ 3 - p ^ 2 - p - 1) := mul_pos (pow_pos hβ 4) hF
  linarith

/-- The bracket of the positive root, in any linearly ordered field (no completeness used). -/
theorem pos_root_bracket (β : K) (hβ : 0 < β) (hroot : β ^ 4 - β ^ 3 - β ^ 2 - β - 1 = 0) :
    (19275619754 : K) ≤ 10000000000 * β ∧ 10000000000 * β ≤ (19275619755 : K) :=
  ⟨root_ge β hβ hroot, root_le β hβ hroot⟩


end

def test : RealTest := ⟨10000000000,19275619754,19275619755,37154951690,37154951694,71618472075,71618472087,10780950778⟩
def machine : Gap.Machine := ⟨id, stepG (-1,-1,-1,-1)⟩

theorem valid (r : ℝ) (hf : r ^ 4 - r ^ 3 - r ^ 2 - r - 1 = 0) : Gap.Valid machine r := by
  refine ⟨rfl, ?_⟩
  rintro ⟨a,b,e,g⟩ d
  simp only [machine, id, stepG, stepXG, evR]
  push_cast
  linear_combination (-(g : ℝ)) * hf

section
local notation "L" => STree.leaf
local notation "N" => STree.node
set_option maxRecDepth 10000
-- 9 states. Only the checker theorem is trusted.
def states : STree :=
  (N (N (N (N L (-1,-1,-1,1) 0 L)
 (-1,-1,1,0) 0 L)
 (-1,0,0,0) 0 (N L (-1,1,0,0) 0 L)
)
 (0,0,0,0) 0 (N (N (N L (1,-1,0,0) 0 L)
 (1,0,0,0) 0 L)
 (1,1,-1,0) 0 (N L (1,1,1,-1) 0 L)
)
)

set_option maxHeartbeats 0 in
theorem checked : Gap.check machine test 1 states = true := by decide +kernel
end

theorem resolves (r : ℝ) (hp : 0 < r) (hf : r ^ 4 - r ^ 3 - r ^ 2 - r - 1 = 0) : Resolves r 1 := by
  obtain ⟨hl,hu⟩ := pos_root_bracket r hp hf
  have hr : 1 < r := by linarith
  have he : test.Encl r := RealTest.encl_of_pos test (by decide +kernel) r
    (by norm_num [test]; exact hl) (by norm_num [test]; exact hu)
  have hv := valid r hf
  have hg : spaced r 1 := Gap.certificate (tree := states) (K := 1) hv hr he (by norm_num [test]) (by decide) checked
  refine resolve r 1 hr (by decide) hg ?_
  intro hk
  omega
end Resolution.S3
