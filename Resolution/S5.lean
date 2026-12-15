module
public import Resolution.Gap
@[expose] public section
open CoincidenceCount
namespace Resolution.S5
-- The two rational bounds are excerpted from the prior MIT entry,
-- CoincidenceCount/Rows/Pisot5.lean (pinned in ORIGINS.md).
section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem root_ge (β : K) (hβ : 0 < β) (hroot : β ^ 3 - β - 1 = 0) : (13247179572 : K) ≤ 10000000000 * β := by
  by_contra hcon
  have hlt : (10000000000 : K) * β < 13247179572 := not_le.mp hcon
  obtain ⟨p, hp⟩ : ∃ p : K, p = 13247179572 / 10000000000 := ⟨_, rfl⟩
  have hpβ : β < p := by
    rw [hp, lt_div_iff₀ (by norm_num)]
    linarith
  have hp0 : 0 < p := lt_trans hβ hpβ
  have hS : 0 < p ^ 2 + β * p + β ^ 2 + β * p ^ 2 + β ^ 2 * p := by positivity
  have hF : p ^ 3 - p - 1 < 0 := by
    rw [hp]
    norm_num
  have key : (p - β) * (p ^ 2 + β * p + β ^ 2 + β * p ^ 2 + β ^ 2 * p) = β ^ 3 * (p ^ 3 - p - 1) := by
    linear_combination (-(p ^ 3)) * hroot
  have h1 : 0 < (p - β) * (p ^ 2 + β * p + β ^ 2 + β * p ^ 2 + β ^ 2 * p) := mul_pos (sub_pos.2 hpβ) hS
  have h2 : β ^ 3 * (p ^ 3 - p - 1) < 0 := mul_neg_of_pos_of_neg (pow_pos hβ 3) hF
  linarith

/-- Every positive root is at most `13247179573/10000000000` (`f` is positive there). -/
theorem root_le (β : K) (hβ : 0 < β) (hroot : β ^ 3 - β - 1 = 0) : 10000000000 * β ≤ (13247179573 : K) := by
  by_contra hcon
  have hlt : (13247179573 : K) < 10000000000 * β := not_le.mp hcon
  obtain ⟨p, hp⟩ : ∃ p : K, p = 13247179573 / 10000000000 := ⟨_, rfl⟩
  have hpβ : p < β := by
    rw [hp, div_lt_iff₀ (by norm_num)]
    linarith
  have hp0 : 0 < p := by
    rw [hp]
    norm_num
  have hS : 0 < β ^ 2 + p * β + p ^ 2 + p * β ^ 2 + p ^ 2 * β := by positivity
  have hF : 0 < p ^ 3 - p - 1 := by
    rw [hp]
    norm_num
  have key : (β - p) * (β ^ 2 + p * β + p ^ 2 + p * β ^ 2 + p ^ 2 * β) = -(β ^ 3 * (p ^ 3 - p - 1)) := by
    linear_combination (p ^ 3) * hroot
  have h1 : 0 < (β - p) * (β ^ 2 + p * β + p ^ 2 + p * β ^ 2 + p ^ 2 * β) := mul_pos (sub_pos.2 hpβ) hS
  have h2 : 0 < β ^ 3 * (p ^ 3 - p - 1) := mul_pos (pow_pos hβ 3) hF
  linarith

/-- The bracket of the positive root, in any linearly ordered field (no completeness used). -/
theorem pos_root_bracket (β : K) (hβ : 0 < β) (hroot : β ^ 3 - β - 1 = 0) :
    (13247179572 : K) ≤ 10000000000 * β ∧ 10000000000 * β ≤ (13247179573 : K) :=
  ⟨root_ge β hβ hroot, root_le β hβ hroot⟩


end

def test : RealTest := ⟨10000000000,13247179572,13247179573,17548776661,17548776664,23247179570,23247179576,30795956240⟩
def machine : Gap.Machine := ⟨fun s => (s.1,s.2.1,s.2.2.1,0), step3 (-1,-1,0)⟩

theorem valid (r : ℝ) (hf : r ^ 3 - r - 1 = 0) : Gap.Valid machine r := by
  refine ⟨rfl, ?_⟩
  rintro ⟨a,b,e,g⟩ d
  simp only [machine, step3, evR]
  push_cast
  linear_combination (-(e : ℝ)) * hf

section
local notation "L" => STree.leaf
local notation "N" => STree.node
set_option maxRecDepth 10000
-- 181 states. Only the checker theorem is trusted.
def states : STree :=
  (N (N (N (N (N (N (N (N L (-5,-1,2,0) 0 L)
 (-4,-3,3,0) 0 L)
 (-4,-2,3,0) 0 (N (N L (-4,-1,2,0) 0 L)
 (-4,-1,3,0) 0 L)
)
 (-4,0,1,0) 0 (N (N (N L (-4,0,2,0) 0 L)
 (-4,0,3,0) 0 L)
 (-4,1,0,0) 0 (N (N L (-4,1,1,0) 0 L)
 (-4,1,2,0) 0 L)
)
)
 (-4,1,3,0) 0 (N (N (N (N L (-3,-3,3,0) 0 L)
 (-3,-2,2,0) 0 L)
 (-3,-2,3,0) 0 (N (N L (-3,-2,4,0) 0 L)
 (-3,-1,1,0) 0 L)
)
 (-3,-1,2,0) 0 (N (N (N L (-3,-1,3,0) 0 L)
 (-3,-1,4,0) 0 L)
 (-3,0,0,0) 0 (N L (-3,0,1,0) 0 L)
)
)
)
 (-3,0,2,0) 0 (N (N (N (N (N L (-3,0,3,0) 0 L)
 (-3,1,0,0) 0 L)
 (-3,1,1,0) 0 (N (N L (-3,1,2,0) 0 L)
 (-3,2,-1,0) 0 L)
)
 (-3,2,0,0) 0 (N (N (N L (-3,2,1,0) 0 L)
 (-3,3,1,0) 0 L)
 (-2,-3,2,0) 0 (N (N L (-2,-3,3,0) 0 L)
 (-2,-2,1,0) 0 L)
)
)
 (-2,-2,2,0) 0 (N (N (N (N L (-2,-2,3,0) 0 L)
 (-2,-2,4,0) 0 L)
 (-2,-1,1,0) 0 (N (N L (-2,-1,2,0) 0 L)
 (-2,-1,3,0) 0 L)
)
 (-2,0,0,0) 0 (N (N (N L (-2,0,1,0) 0 L)
 (-2,0,2,0) 0 L)
 (-2,1,-1,0) 0 (N L (-2,1,0,0) 0 L)
)
)
)
)
 (-2,1,1,0) 0 (N (N (N (N (N (N L (-2,1,2,0) 0 L)
 (-2,2,-2,0) 0 L)
 (-2,2,-1,0) 0 (N (N L (-2,2,0,0) 0 L)
 (-2,2,1,0) 0 L)
)
 (-2,3,-1,0) 0 (N (N (N L (-2,3,0,0) 0 L)
 (-1,-4,2,0) 0 L)
 (-1,-3,2,0) 0 (N (N L (-1,-3,3,0) 0 L)
 (-1,-2,1,0) 0 L)
)
)
 (-1,-2,2,0) 0 (N (N (N (N L (-1,-2,3,0) 0 L)
 (-1,-1,0,0) 0 L)
 (-1,-1,1,0) 0 (N (N L (-1,-1,2,0) 0 L)
 (-1,-1,3,0) 0 L)
)
 (-1,0,-1,0) 0 (N (N (N L (-1,0,0,0) 0 L)
 (-1,0,1,0) 0 L)
 (-1,0,2,0) 0 (N L (-1,1,-1,0) 0 L)
)
)
)
 (-1,1,0,0) 0 (N (N (N (N (N L (-1,1,1,0) 0 L)
 (-1,2,-2,0) 0 L)
 (-1,2,-1,0) 0 (N (N L (-1,2,0,0) 0 L)
 (-1,3,-2,0) 0 L)
)
 (-1,3,-1,0) 0 (N (N (N L (-1,3,0,0) 0 L)
 (-1,4,-1,0) 0 L)
 (0,-4,2,0) 0 (N L (0,-3,1,0) 0 L)
)
)
 (0,-3,2,0) 0 (N (N (N (N L (0,-3,3,0) 0 L)
 (0,-2,0,0) 0 L)
 (0,-2,1,0) 0 (N (N L (0,-2,2,0) 0 L)
 (0,-2,3,0) 0 L)
)
 (0,-1,-1,0) 0 (N (N (N L (0,-1,0,0) 0 L)
 (0,-1,1,0) 0 L)
 (0,-1,2,0) 0 (N L (0,0,-1,0) 0 L)
)
)
)
)
)
 (0,0,0,0) 0 (N (N (N (N (N (N (N L (0,0,1,0) 0 L)
 (0,1,-2,0) 0 L)
 (0,1,-1,0) 0 (N (N L (0,1,0,0) 0 L)
 (0,1,1,0) 0 L)
)
 (0,2,-3,0) 0 (N (N (N L (0,2,-2,0) 0 L)
 (0,2,-1,0) 0 L)
 (0,2,0,0) 0 (N (N L (0,3,-3,0) 0 L)
 (0,3,-2,0) 0 L)
)
)
 (0,3,-1,0) 0 (N (N (N (N L (0,4,-2,0) 0 L)
 (1,-4,1,0) 0 L)
 (1,-3,0,0) 0 (N (N L (1,-3,1,0) 0 L)
 (1,-3,2,0) 0 L)
)
 (1,-2,0,0) 0 (N (N (N L (1,-2,1,0) 0 L)
 (1,-2,2,0) 0 L)
 (1,-1,-1,0) 0 (N L (1,-1,0,0) 0 L)
)
)
)
 (1,-1,1,0) 0 (N (N (N (N (N L (1,0,-2,0) 0 L)
 (1,0,-1,0) 0 L)
 (1,0,0,0) 0 (N (N L (1,0,1,0) 0 L)
 (1,1,-3,0) 0 L)
)
 (1,1,-2,0) 0 (N (N (N L (1,1,-1,0) 0 L)
 (1,1,0,0) 0 L)
 (1,2,-3,0) 0 (N (N L (1,2,-2,0) 0 L)
 (1,2,-1,0) 0 L)
)
)
 (1,3,-3,0) 0 (N (N (N (N L (1,3,-2,0) 0 L)
 (1,4,-2,0) 0 L)
 (2,-3,0,0) 0 (N (N L (2,-3,1,0) 0 L)
 (2,-2,-1,0) 0 L)
)
 (2,-2,0,0) 0 (N (N (N L (2,-2,1,0) 0 L)
 (2,-2,2,0) 0 L)
 (2,-1,-2,0) 0 (N L (2,-1,-1,0) 0 L)
)
)
)
)
 (2,-1,0,0) 0 (N (N (N (N (N (N L (2,-1,1,0) 0 L)
 (2,0,-2,0) 0 L)
 (2,0,-1,0) 0 (N (N L (2,0,0,0) 0 L)
 (2,1,-3,0) 0 L)
)
 (2,1,-2,0) 0 (N (N (N L (2,1,-1,0) 0 L)
 (2,2,-4,0) 0 L)
 (2,2,-3,0) 0 (N (N L (2,2,-2,0) 0 L)
 (2,2,-1,0) 0 L)
)
)
 (2,3,-3,0) 0 (N (N (N (N L (2,3,-2,0) 0 L)
 (3,-3,-1,0) 0 L)
 (3,-2,-1,0) 0 (N (N L (3,-2,0,0) 0 L)
 (3,-2,1,0) 0 L)
)
 (3,-1,-2,0) 0 (N (N (N L (3,-1,-1,0) 0 L)
 (3,-1,0,0) 0 L)
 (3,0,-3,0) 0 (N L (3,0,-2,0) 0 L)
)
)
)
 (3,0,-1,0) 0 (N (N (N (N (N L (3,0,0,0) 0 L)
 (3,1,-4,0) 0 L)
 (3,1,-3,0) 0 (N (N L (3,1,-2,0) 0 L)
 (3,1,-1,0) 0 L)
)
 (3,2,-4,0) 0 (N (N (N L (3,2,-3,0) 0 L)
 (3,2,-2,0) 0 L)
 (3,3,-3,0) 0 (N L (4,-1,-3,0) 0 L)
)
)
 (4,-1,-2,0) 0 (N (N (N (N L (4,-1,-1,0) 0 L)
 (4,-1,0,0) 0 L)
 (4,0,-3,0) 0 (N (N L (4,0,-2,0) 0 L)
 (4,0,-1,0) 0 L)
)
 (4,1,-3,0) 0 (N (N (N L (4,1,-2,0) 0 L)
 (4,2,-3,0) 0 L)
 (4,3,-3,0) 0 (N L (5,1,-2,0) 0 L)
)
)
)
)
)
)

set_option maxHeartbeats 0 in
theorem checked : Gap.check machine test 13 states = true := by decide +kernel
end

set_option maxHeartbeats 1000000 in
theorem resolves (r : ℝ) (hp : 0 < r) (hf : r ^ 3 - r - 1 = 0) : Resolves r 13 := by
  obtain ⟨hl,hu⟩ := pos_root_bracket r hp hf
  have hr : 1 < r := by linarith
  have he : test.Encl r := RealTest.encl_of_pos test (by decide +kernel) r
    (by norm_num [test]; exact hl) (by norm_num [test]; exact hu)
  have hv := valid r hf
  have hg : spaced r 13 := Gap.certificate (tree := states) (K := 13) hv hr he (by norm_num [test]) (by decide) checked
  refine resolve r 13 hr (by decide) hg ?_
  intro hk
  let u : Word 17 := ![1,0,0,1,0,1,1,0,1,0,0,1,0,1,0,0,1]
  let v : Word 17 := ![0,0,1,0,1,0,0,1,0,1,0,0,1,0,1,1,0]
  refine ⟨17,u,v,Gap.witness (K := 13) hv hr he u v (4,1,-3,0) ?_ (by decide +kernel) (by decide +kernel) hk⟩
  unfold u v
  decide +kernel
end Resolution.S5
