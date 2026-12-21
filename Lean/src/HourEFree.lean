import HourEReverse
import HourFundamental
import GeWKBHankel

/-! A free delta source at arbitrary frequency and pole. Applying the
volume inverse to a test function proves the normalization. Integrability
at tests vanishing at the pole follows by subtracting two tests whose
values at the pole are nonzero. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Set Filter MeasureTheory
open scoped Real Topology ContDiff
open Helmholtz.Data (Plane)
open Helmholtz.HourD (ClassicalFacts dx_twice_cont dx_compact laplace_dx classical_forced
  sommerfeld_radiates)
open Helmholtz.Direct.Comparison (freeField freeKernel dx residual lap_dx dx_smooth dx_add)
open Helmholtz.Instability.P1HS.Cone.Source (compact_sommerfeld)
open Helmholtz.WaveWindow.Control (homogeneous_difference)
open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Paper.WKB (freesource freeRay hankelScale)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint)
open Helmholtz.Optimality.AngularParity.Disk (pointKernel gap)
open Helmholtz.Optimality.AngularParity.Disk.Wide (pointE_axis)
set_option maxHeartbeats 2100000

variable {H : Helmholtz.Radial.Profile} {φ ψ : Wave} {k : ℝ}

def testLoadE (k : ℝ) (φ : Wave) : Wave :=
  -(dx 0 (dx 0 φ) + dx 1 (dx 1 φ)) - (fun x => (k:ℂ)^2*φ x)

theorem testRecoverE (c : ClassicalFacts H) (hk : 0 < k)
    (hφ : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) :
    freeField H k (testLoadE k φ) = φ := by
  have hc : Continuous (testLoadE k φ) :=
    ((dx_twice_cont 0 hφ).add (dx_twice_cont 1 hφ)).neg.sub
      (continuous_const.mul hφ.continuous)
  have hs' : HasCompactSupport (testLoadE k φ) :=
    ((dx_compact 0 (dx_compact 0 hs)).add (dx_compact 1 (dx_compact 1 hs))).neg.sub
      (show HasCompactSupport ((fun _ : Plane => (k:ℂ)^2)*φ) from hs.mul_left)
  obtain ⟨h₁,h₂,h₃⟩ := c.green k hk _ (hc.memLp_of_hasCompactSupport hs') hs'
  have he : ∀ x, residual 1 k φ x = -testLoadE k φ x := by
    intro x
    simp [Helmholtz.Direct.Comparison.residual,laplace_dx hφ,testLoadE] <;> ring
  apply sub_eq_zero.mp
  exact c.unique 1 contDiff_const (fun _ => zero_lt_one) (fun _ _ => rfl) _ hk _
    (h₁.sub hφ.continuous)
    (homogeneous_difference h₂ (classical_forced hφ he) (ae_of_all _ fun _ => rfl))
    (h₃.sub (sommerfeld_radiates hφ (compact_sommerfeld hs k)))

theorem testProductE_int (c : ClassicalFacts H) (hk : 0 < k)
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (y : Plane) :
    Integrable (fun x => freeKernel H k y x * testLoadE k φ x) := by
  have hi (f : Wave) (hf : ContDiff ℝ ∞ f) (ht : HasCompactSupport f) (hy : f y ≠ 0) :
      Integrable (fun x => freeKernel H k y x * testLoadE k f x) := by
    by_contra h
    have he := congrFun (testRecoverE c hk (hf.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)) ht) y
    rw [freeField,integral_undef h] at he
    exact hy he.symm
  by_cases hy : φ y = 0
  · let χ : ContDiffBump y := ⟨1,2,zero_lt_one,by norm_num⟩
    let χ' : Wave := fun z => (χ z:ℂ)
    have hd : ContDiff ℝ ∞ χ' := Complex.ofRealCLM.contDiff.comp χ.contDiff
    have ht : HasCompactSupport χ' := χ.hasCompactSupport.comp_left Complex.ofReal_zero
    have hy' : χ' y = 1 := by
      simp [χ',χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)]
    have hi' := (hi (φ+χ') (hφ.add hd) (hs.add ht) (by simp [hy,hy'])).sub
      (hi χ' hd ht (by simp [hy']))
    apply hi'.congr
    filter_upwards with x
    simp only [Pi.sub_apply,testLoadE,Pi.add_apply,Pi.neg_apply,dx_add _ hφ hd,
      dx_add _ (dx_smooth _ hφ) (dx_smooth _ hd)]
    ring
  exact hi φ hφ hs hy

theorem freeScaleE (hk : 0 < k) (hφ : ContDiff ℝ ∞ φ) (y x : Plane) :
    freesource H y k x * testAction (1/k) 1 φ x =
      (((1/k:ℝ):ℂ)^2*(Real.sqrt k:ℂ)) * (freeKernel H k y x * testLoadE k φ x) := by
  have hn : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  simp only [freesource,freeRay,hankelScale,testAction,lap_dx hφ,Pi.one_apply,
    freeKernel,testLoadE,Pi.sub_apply,Pi.add_apply,Pi.neg_apply]
  push_cast
  field_simp
  <;> ring

theorem freePointE (c : ClassicalFacts H) (s : Survey) (hk : 0 < k) (t : ℝ) :
    equation (1/k) 1 (freesource H (boundaryPoint s.b t) k) (pointMass s k t) := by
  intro φ hd hs
  let y := boundaryPoint s.b t
  simp_rw [freeScaleE hk hd]
  refine ⟨(testProductE_int c hk hd hs y).const_mul _,?_⟩
  rw [integral_const_mul]
  exact congrArg ((((1/k:ℝ):ℂ)^2*(Real.sqrt k:ℂ)) * ·)
    (congrFun (testRecoverE c hk (hd.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)) hs) y)

theorem freeKernelE (H : Helmholtz.Radial.Profile) (s : Survey) (k t : ℝ) (x : Plane) :
    freesource H (boundaryPoint s.b t) k x =
      (Real.sqrt k:ℂ) * pointKernel H k s.b (t/s.b) x := by
  rw [freesource,freeRay,hankelScale,pointE_axis,norm_sub_rev x,
    pointKernel,gap]
  ring

end Helmholtz.Simple.Upper
end
