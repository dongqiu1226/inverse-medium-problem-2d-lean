import Helmholtz.P1S6Characteristic

/-! Lemma 6.3, lines 2513–2555. Class C. Smooth regularized reciprocal. The auxiliary cutoff is contained inside the region where the characteristic cutoff equals one. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

open Filter
open scoped Topology

def divide (s : ℝ) := (1-cutoff (2*s))/s

theorem divide_far {s : ℝ} (h : 1/16 ≤ |s|) : divide s = s⁻¹ := by
  have hc : 1/8 ≤ |2*s| := by
    rw [abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))]
    linarith
  rw [divide,cutoff_zero hc,sub_zero,one_div]

theorem divide_near {s : ℝ} (h : |s| ≤ 1/32) : divide s = 0 := by
  have hc : |2*s| ≤ 1/16 := by
    rw [abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))]
    linarith
  rw [divide,cutoff_one hc,sub_self,zero_div]

theorem divide_smooth : ContDiff ℝ ∞ divide := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : s = 0
  · subst s
    have he : divide =ᶠ[𝓝 0] (fun _ => (0:ℝ)) := by
      have hp : |(0:ℝ)| < 1/32 := by norm_num
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hp)] with t ht
      exact divide_near (le_of_lt ht)
    exact contDiffAt_const.congr_of_eventuallyEq he
  have hc : ContDiff ℝ ∞ (fun y : ℝ => 1-cutoff (2*y)) :=
    contDiff_const.sub (cutoff.contDiff.comp ((contDiff_const (c:=(2:ℝ))).mul contDiff_id))
  exact hc.contDiffAt.div contDiffAt_id hs

theorem divide_local {s : ℝ} (h : 1 < |s|) :
    divide =ᶠ[𝓝 s] (fun t => s⁻¹ • divide (s⁻¹ • t)) := by
  have hp : s ≠ 0 := abs_pos.mp (by linarith)
  have hr : 1/16 < |s⁻¹ • s| := by rw [smul_eq_mul,inv_mul_cancel₀ hp];norm_num
  have hc : Continuous (fun y : ℝ => |s⁻¹ • y|) := by fun_prop
  filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h),
    hc.continuousAt.eventually (lt_mem_nhds hr)] with y hy hz
  rw [divide_far (by linarith : 1/16 ≤ |y|),divide_far (le_of_lt hz),
    smul_eq_mul,smul_eq_mul,mul_inv,inv_inv,← mul_assoc,inv_mul_cancel₀ hp,one_mul]

#print axioms divide
#print axioms divide_far
#print axioms divide_near
#print axioms divide_smooth
#print axioms divide_local
end Model
end Helmholtz.Instability.P1Flow

