import P1S5CylinderValues
import P1S5MetricVariation

/-!
Class C. Lemma 5.5, source/main.tex 1678–1684.
The time change between a unit optical ray and an affine
minimizer is proved using only positions and velocities.
The degenerate interval at coincident endpoints is allowed.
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

def AffineParameter (H : Cylinder) (T : ℝ) (a : Medium) (γ : OpticalComparison.Rays) : Prop :=
  ∀ z : ArcPair, ∃ L ∈ Icc 0 T,
    (∀ t ∈ Icc 0 T, L < t → H.silent (z,t)) ∧
    ∀ v ∈ Icc (0:ℝ) 1,
      let x := γ z.1 z.2 v
      (‖x‖ < 1 → H.P (z,L*v) = x ∧ H.W (z,L*v) = (a.n x)⁻¹ ∧
        ‖deriv (γ z.1 z.2) v‖ = L / speed a x) ∧
      (1 ≤ ‖x‖ → H.silent (z,L*v))

theorem restricted_value (hs : tsupport f ⊆ ball (0:Plane) 1)
    {x : Plane} (hx : 1 ≤ ‖x‖) : f x = 0 := by
  by_contra h
  exact (not_lt.mpr hx) (by simpa [mem_ball] using hs (subset_tsupport _ h))

theorem restricted_product (hs : tsupport f ⊆ ball (0:Plane) 1) {p : ArcPair × ℝ}
    (hh : H.silent p) : H.integrand f p = 0 := by
  rcases hh with hh|hh
  · simp [Cylinder.integrand,restricted_value hs hh]
  simp [Cylinder.integrand,hh.1]

theorem affinely_timed (h : AffineParameter H T a γ) : TimeParameter H T a γ := by
  intro f hf hs z
  obtain ⟨L,hL,hl,ha⟩ := h z
  let g := fun t => H.integrand f (z,t)
  have hg : Continuous g :=
    (H.density.continuous.mul (hf.comp H.position.continuous)).comp
      (continuous_const.prodMk continuous_id)
  have he : ∀ t ∈ Icc 0 T, g t = (Icc 0 L).indicator g t := by
    intro t ht
    rcases le_or_gt t L with hn|hn
    · exact (indicator_of_mem (show t ∈ Icc 0 L from ⟨ht.1,hn⟩) g).symm
    rw [indicator_of_notMem (show t ∉ Icc 0 L from fun h => hn.not_ge h.2)]
    exact restricted_product hs (hl t ht hn)
  have he' := (cylinder_integral hL.2 hg.integrableOn_Icc he).2
  have hv := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) g L
  rw [mul_zero,mul_one,intervalIntegral.integral_of_le hL.1,←integral_Icc_eq_integral_Ioc] at hv
  refine he'.trans (hv.symm.trans ?_)
  rw [smul_eq_mul,←intervalIntegral.integral_const_mul,length]
  apply intervalIntegral.integral_congr
  intro v h₀
  rw [uIcc_of_le zero_le_one] at h₀
  obtain ⟨hp,hq⟩ := ha v h₀
  rcases lt_or_ge ‖γ z.1 z.2 v‖ 1 with hh|hh
  · obtain ⟨hx,hw,hd⟩ := hp hh
    have hpos : 0 < speed a (γ z.1 z.2 v) := Real.sqrt_pos.mpr (a.pos _)
    have hsq : speed a (γ z.1 z.2 v) ^ 2 = a.n (γ z.1 z.2 v) := Real.sq_sqrt (a.pos _).le
    simp only [g,Cylinder.integrand,Pi.mul_apply,Function.comp_apply,hx,hw,hd,←hsq]
    field_simp
  simp [g,restricted_product hs (hq hh),restricted_value hs hh]

#print axioms restricted_value
#print axioms restricted_product
#print axioms affinely_timed
end Helmholtz.Interfaces.RayForms
end
