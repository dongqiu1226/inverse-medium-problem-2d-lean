import P1S5ParametricRows
import P1S5Secant

/-!
Class C. Lemma 5.5, source/main.tex 1678–1684.
Convert the first variation into convergence of the scaled
tangential derivative in the boundary L² space.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1400000
variable {b T : ℝ} {n : Medium} {u : Rays} {τ : ExitTimes}
  {f g : Plane → ℝ} {v : Contrast} {E : EndpointChange b} {F : ArcPair × ℝ → ℝ}
variable {H : Cylinder}
open Helmholtz.Simple
open Helmholtz.Simple.OpticalComparison (speed length travel gap Minimizing Joint Incoming FlatDiagonal tangent)
variable {a d : Medium} {γ η : OpticalComparison.Rays} {t : ℝ}

theorem secant_trace {i : Test 1} (h : ContDiff ℝ 1 F)
    (he : ∀ z, F (z,0) = (2:ℝ)⁻¹ * H.row T i z) :
    secantData b h 0 = (2:ℝ)⁻¹ • H.tangentData b T i := by
  have he' : (fun z => F (z,0)) = fun z => (2:ℝ)⁻¹ * H.row T i z := funext he
  apply Lp.ext
  filter_upwards [secant_ae b h 0,Lp.coeFn_smul ((2:ℝ)⁻¹) (H.tangentData b T i),
    H.tangent_ae b T i] with z hz hg hd
  rw [hz,hg,Pi.smul_apply,hd,←arc_slice h,ds,he',
    fderiv_const_mul ((H.row_regular T i).differentiable (by norm_num) z)]
  rfl

theorem secant_limit {i : Test 1} (h : ContDiff ℝ 1 F)
    (he : ∀ z, F (z,0) = (2:ℝ)⁻¹ * H.row T i z) :
    Tendsto (fun t : ℝ => t⁻¹ • (t • secantData b h t))
      (𝓝[≠] (0:ℝ)) (𝓝 ((2:ℝ)⁻¹ • H.tangentData b T i)) := by
  rw [←secant_trace h he]
  refine ((secant_cont b h).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (inv_smul_smul₀ (show t ≠ 0 from ht) _).symm

theorem secant_measure (h : ContDiff ℝ 1 F)
    (he : ∀ s r, gap d a η γ s r = t * F ((s,r),t)) (b : ℝ) :
    ∀ᵐ z ∂boundaryMeasure b, (t • secantData b h t : OutData b) z =
      deriv (fun s => gap d a η γ s z.2) z.1 := by
  filter_upwards [Lp.coeFn_smul t (secantData b h t),secant_ae b h t] with z hz hg
  rw [hz,Pi.smul_apply,hg,smul_eq_mul,secant_slope h he z]

#print axioms secant_trace
#print axioms secant_limit
#print axioms secant_measure
end Helmholtz.Interfaces.RayForms
end
