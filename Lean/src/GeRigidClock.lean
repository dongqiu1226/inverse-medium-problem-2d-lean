import GeRigidGlancing

/-!
Lemma 5.3, lines 1568–1573 and Lemma 5.9. Classification C.
A C¹ clock that stops at zero. Concatenating curves without stopping
would not preserve the precise admissible class in diskDistance.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

def ramp (u : ℝ) := u*max u 0

theorem ramp_derivative (u : ℝ) : HasDerivAt ramp (2*max u 0) u := by
  rcases lt_trichotomy u 0 with h|h|h
  · rw [max_eq_right h.le,mul_zero]
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with v hv
    simp [ramp,max_eq_right (mem_Iio.mp hv).le]
  · subst u
    simp only [max_self,mul_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    have hh : Tendsto (fun v : ℝ ↦ max v 0) (𝓝[≠] 0) (𝓝 0) := by
      have hu : Continuous (fun v : ℝ ↦ max v 0) := by fun_prop
      simpa using (hu.tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hn : v ≠ 0 := hv
    simp [slope_def_field,ramp,hn]
  · rw [max_eq_left h.le]
    have hd : HasDerivAt (fun v : ℝ ↦ v*v) (2*u) u := by
      simpa [two_mul] using! (hasDerivAt_id' u).mul (hasDerivAt_id' u)
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with v hv
    simp [ramp,max_eq_left (mem_Ioi.mp hv).le]

theorem ramp_regular : ContDiff ℝ 1 ramp := by
  have hd : Differentiable ℝ ramp := fun u ↦ (ramp_derivative u).differentiableAt
  have hc : Continuous (deriv ramp) := by
    have he : deriv ramp = fun u ↦ 2*max u 0 := funext (fun u ↦ (ramp_derivative u).deriv)
    rw [he]
    fun_prop
  exact contDiff_one_iff_deriv.mpr ⟨hd,hc⟩

def Clock (q : ℝ → ℝ) :=
  ContDiff ℝ 1 q ∧ MapsTo q seg seg ∧ q 0 = 0 ∧ q 1 = 1 ∧
    ∀ t ∈ seg, 0 ≤ deriv q t

def depart (t : ℝ) := ramp (2*t-1)
def arrive (t : ℝ) := 1-ramp (1-2*t)

theorem depart_diff (t : ℝ) :
    HasDerivAt depart ((2*max (2*t-1) 0)*2) t := by
  have hd : HasDerivAt (fun u : ℝ ↦ 2*u-1) 2 t := by
    simpa using ((hasDerivAt_id' t).const_mul 2).sub_const 1
  exact (ramp_derivative (2*t-1)).comp t hd

theorem arrive_diff (t : ℝ) :
    HasDerivAt arrive (-((2*max (1-2*t) 0)*(-2))) t := by
  have hd : HasDerivAt (fun u : ℝ ↦ 1-2*u) (-2) t := by
    simpa using ((hasDerivAt_id' t).const_mul 2).const_sub 1
  exact ((ramp_derivative (1-2*t)).comp t hd).const_sub 1

#print axioms ramp_derivative
#print axioms ramp_regular
#print axioms depart_diff
#print axioms arrive_diff
end Helmholtz.Simple.Rigidity
end
