import P1S5Gradient
import P1S5KernelLimit

/-!
Class C. Lemma 5.5, source/main.tex 1678–1684.
Measure the physical test and its first derivatives before
performing any ray substitution.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel
open MeasureTheory Set Metric Filter FourierTransform
open scoped Topology ContDiff
set_option maxHeartbeats 1700000

variable {f g : Plane → ℝ} {v w : Contrast} {U V : State}

def sourceMass (f : Plane → ℝ) (x : Plane) :=
  f x ^ 2 + component f 0 x ^ 2 + component f 1 x ^ 2

theorem sourceMass_nonnegative (f : Plane → ℝ) (x : Plane) : 0 ≤ sourceMass f x := by
  unfold sourceMass
  positivity

theorem TestSource.mass_continuous (h : TestSource f v) : Continuous (sourceMass f) :=
  ((h.regular.continuous.pow 2).add ((h.component_test 0).1.pow 2)).add ((h.component_test 1).1.pow 2)

theorem TestSource.component_energy (h : TestSource f v) (hu : HOneCoordinate v U) (j : Fin 2) :
    Integrable (fun x => component f j x ^ 2) ∧
      (∫ x, component f j x ^ 2) ≤ ‖U‖^2 := by
  obtain ⟨hc,hk⟩ := h.component_test j
  have hm : MemLp (component f j) 2 volume := hc.memLp_of_hasCompactSupport hk
  let w := hm.toLp (component f j)
  have hi : Integrable (⇑w) volume :=
    (hc.integrable_of_hasCompactSupport hk).congr hm.coeFn_toLp.symm
  have he : liftR w =ᵐ[volume] complexify (component f j) := by
    filter_upwards [hm.coeFn_toLp] with x hx
    change (w x:ℂ) = _
    exact congrArg Complex.ofReal hx
  have hE : ‖w‖^2 = ∫ x, component f j x ^ 2 := by
    rw [real_energy]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    exact congrArg (· ^ 2) hx
  refine ⟨hm.integrable_sq,?_⟩
  rw [←hE,←freq_norm]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h.fourier,lift_fourier hi,hu] with ξ hξ hg hU
  rw [hU,norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (weight_one ξ)),hξ,
    hg,Real.fourier_congr_ae he]
  exact component_change h.regular h.compact j ξ

theorem TestSource.mass_energy (h : TestSource f v) (hu : HOneCoordinate v U) :
    Integrable (sourceMass f) ∧ (∫ x, sourceMass f x) ≤ 3*‖U‖^2 := by
  obtain ⟨h₀,h₀'⟩ := h.component_energy hu 0
  obtain ⟨h₁,h₁'⟩ := h.component_energy hu 1
  have h₂ := (h.regular.continuous.memLp_of_hasCompactSupport
    (p:=2) (μ:=volume) h.compact).integrable_sq
  have hE : (∫ x, f x ^ 2) = ‖v‖^2 := by
    rw [real_energy]
    apply integral_congr_ae
    filter_upwards [h.represents] with x hx
    rw [hx]
  have hv : ‖v‖ ≤ ‖U‖ := by
    rw [←freq_norm]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hu] with ξ hξ
    rw [hξ,norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (weight_one ξ))]
    exact le_mul_of_one_le_left (norm_nonneg _) (weight_one ξ)
  refine ⟨(h₂.add h₀).add h₁,?_⟩
  unfold sourceMass
  have ha : Integrable (fun x => f x ^ 2 + component f 0 x ^ 2) := h₂.add h₀
  rw [integral_add ha h₁,integral_add h₂ h₀,hE]
  linarith [pow_le_pow_left₀ (norm_nonneg _) hv 2]

#print axioms sourceMass_nonnegative
#print axioms TestSource.mass_continuous
#print axioms TestSource.component_energy
#print axioms TestSource.mass_energy
end Helmholtz.Interfaces.RayForms
end
