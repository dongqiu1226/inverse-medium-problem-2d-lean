import Helmholtz.P1S5ProjectTwo
import Helmholtz.Concentration

/-!
Class C. Lemma 5.9, source/main.tex 3082–3112.
Spatial differentiability of each projected phase follows from
a pointwise quadratic remainder and a uniform angular C² estimate.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open Helmholtz.Concentration AddCircle Real Filter Metric
open scoped Topology
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1400000

def differential (x y : Wave) : Plane →L[ℝ] Wave :=
  (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).smulRight x +
  (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).smulRight y

variable {X X' Y Y' : Wave}

theorem Graph.add (hx : Graph X X') (hy : Graph Y Y') : Graph (X+Y) (X'+Y') :=
  fun t => (hx t).add (hy t)

theorem Graph.project_add (hx : Graph X X') (hy : Graph Y Y') (σ : Bool) :
    project σ (X+Y) = project σ X + project σ Y := by
  simpa using hx.project_sub (hy.smul (-1)) σ |>.trans
    (congrArg (project σ X - ·) (hy.project_smul (-1) σ))

theorem Graph.differential (hx : Graph X X') (hy : Graph Y Y') (z : Plane) :
    Graph (P1S5Angular.differential X Y z) (P1S5Angular.differential X' Y' z) :=
  (hx.smul (z 0)).add (hy.smul (z 1))

theorem project_differential (hx : Graph X X') (hy : Graph Y Y') (z : Plane) (σ : Bool) :
    project σ (differential X Y z) = differential (project σ X) (project σ Y) z := by
  change project σ (z 0 • X + z 1 • Y) = z 0 • project σ X + z 1 • project σ Y
  rw [(hx.smul _).project_add (hy.smul _),hx.project_smul,hy.project_smul]

theorem project_spatial {B : ℝ} {z : Plane} {F F' F'' : Plane → Wave}
    {X'' Y'' : Wave} (hB : 0 ≤ B) (hz : ‖z‖ < 1)
    (hf : ∀ y, ‖y‖ ≤ 1 → Graph (F y) (F' y) ∧ Graph (F' y) (F'' y) ∧ ‖F'' y‖ ≤ B)
    (hx : Graph X X') (hx' : Graph X' X'') (hy : Graph Y Y') (hy' : Graph Y' Y'')
    (hr : ∀ y, ‖y‖ ≤ 1 → ‖F y-F z-differential X Y (y-z)‖ ≤ B*‖y-z‖^2)
    (σ : Bool) :
    HasFDerivAt (fun y => project σ (F y)) (differential (project σ X) (project σ Y)) z := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let C := 2*B+‖differential X'' Y''‖
  have hc : B ≤ C := by unfold C; linarith [norm_nonneg (differential X'' Y'')]
  have ht : Continuous (fun y : Plane => 3*C*√‖y-z‖) := by fun_prop
  have ht' : 3*C*√‖z-z‖ < ε := by simpa using hε
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds ht'),
    continuous_norm.continuousAt.eventually (gt_mem_nhds hz),ball_mem_nhds z zero_lt_one]
    with y hy₀ hy₁ hy₂
  by_cases he : y = z
  · simp [he]
  obtain ⟨hyf,hyf',hyf''⟩ := hf y hy₁.le
  obtain ⟨hzf,hzf',hzf''⟩ := hf z hz.le
  let R := differential X'' Y''
  have hb : ‖F'' y-F'' z-R (y-z)‖ ≤ C := by
    have hl : ‖y-z‖ ≤ 1 := (show ‖y-z‖ < 1 by rwa [mem_ball,dist_eq_norm] at hy₂).le
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_)
      ((R.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hl)))
    rw [two_mul B]
    exact add_le_add hyf'' hzf''
  have he' := ((hyf.sub hzf).sub (hx.differential hy _)).bound_two
    ((hyf'.sub hzf').sub (hx'.differential hy' _)) (norm_sub_pos_iff.mpr he)
    ((hr y hy₁.le).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))) hb σ
  rw [(hyf.sub hzf).project_sub (hx.differential hy _),hyf.project_sub hzf,
    project_differential hx hy] at he'
  exact he'.trans (mul_le_mul_of_nonneg_right hy₀.le (norm_nonneg _))

#print axioms Graph.add
#print axioms Graph.project_add
#print axioms Graph.differential
#print axioms project_differential
#print axioms project_spatial
end Helmholtz.P1S5Angular
end
