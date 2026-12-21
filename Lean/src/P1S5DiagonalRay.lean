import P1S5SpeedSupport
import P1S5Launch

/-!
Class C. Lemma 5.5, source/main.tex 1678–1682.
A minimizing diagonal path is constant by positivity of the
optical integrand and the fundamental theorem of calculus.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1400000
open Helmholtz.Simple.OpticalComparison (speed length travel gap Minimizing Allowed point Joint FlatDiagonal)
open Helmholtz.Simple
variable {b t : ℝ} {a d : Medium} {f : Plane → ℝ} {γ η : OpticalComparison.Rays}

theorem boundary_radius (hb : 1 < b) (s : ℝ) : ‖point b s‖ = b := by
  have he : point b s = b • radial (s/b) := by
    ext j
    fin_cases j <;> simp [point,radial] <;> ring
  rw [he,norm_smul,radial_unit,mul_one,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hb)]

theorem zero_path {c : ℝ → Plane} (hc : ContDiff ℝ 1 c) (hl : length (speed a) c ≤ 0)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : c u = c 0 := by
  let G := fun t => speed a (c t) * ‖deriv c t‖
  have hG : Continuous G :=
    (a.cont.sqrt.comp hc.continuous).mul (contDiff_one_iff_deriv.mp hc).2.norm
  have hp (t : ℝ) : 0 < speed a (c t) := Real.sqrt_pos.mpr (a.pos _)
  have hn (t : ℝ) : 0 ≤ G t := mul_nonneg (hp t).le (norm_nonneg _)
  have he : (∫ t in (0:ℝ)..1, G t) = 0 :=
    le_antisymm hl (intervalIntegral.integral_nonneg zero_le_one (fun t _ => hn t))
  have he' := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
    (Eventually.of_forall hn) (hG.intervalIntegrable 0 1)).mp he
  have hz : deriv c =ᵐ[volume.restrict (Ioc 0 u)] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hu.2) he'] with t ht
    exact norm_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (hp t).ne')
  apply sub_eq_zero.mp
  rw [←intervalIntegral.integral_deriv_eq_sub
    (fun t _ => hc.differentiable (by norm_num) t)
    ((contDiff_one_iff_deriv.mp hc).2.intervalIntegrable 0 u),
    intervalIntegral.integral_of_le hu.1]
  exact integral_eq_zero_of_ae hz

theorem diagonal_ray (hb : 1 < b) (ha : Minimizing b a γ) {s r : ℝ}
    (he : point b s = point b r) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    γ s r u = point b s := by
  have hc : Allowed b s r (fun _ => point b s) := by
    refine ⟨contDiff_const,rfl,he,fun _ _ => ?_⟩
    simp [mem_closedBall,boundary_radius hb]
  have hl := (ha s r).2 _ hc
  have hz : length (speed a) (fun _ => point b s) = 0 := by simp [length]
  rw [hz] at hl
  exact (zero_path (ha s r).1.1 hl hu).trans (ha s r).1.2.1

#print axioms boundary_radius
#print axioms zero_path
#print axioms diagonal_ray
end Helmholtz.Interfaces.RayForms
end
