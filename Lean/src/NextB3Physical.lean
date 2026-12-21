import NextB3Panel
import NextB1Calibration
import NextB1Growth
import WFB2EscapeScale

/-! Match the polar fan to the global endpoint path and the Volterra
definition of the Jacobi density. No extra comparison of amplitudes
and no independent distance identity are assumed. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Cone
open Helmholtz.Data (Plane Medium)
open Helmholtz.Paper.WKB
open Helmholtz.Concentration (direction)
open Helmholtz.Concentration.BTwo (direction_unit)
open Helmholtz.Interfaces.RayForms (scale_orbit rescaleOrbit initialSpeed)
open Helmholtz.Convexity (solution components)
open Helmholtz.WFB1.Rays (gauss gauss_regular)
open Helmholtz.WFB1.Jacobi (FieldAt field_value)
open Helmholtz.Simple.Upper.Incoming.Boundary
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology unitInterval
set_option maxHeartbeats 1800000

def OrbitLaw (n : Medium) (y : Plane) (X : ChartMap) :=
  ∀ θ, ∃ Z : Orbit, solution n y (direction θ) Z ∧ ∀ v, X v θ = (Z v).1

variable {n : Medium} {y : Plane} {X : ChartMap} {b r R u θ T : ℝ} {p : Beam}

theorem OrbitLaw.matching (h : OrbitLaw n y X) (hu : 0 < u) (hy : 1 ≤ ‖y‖)
    (hv : ValidPair n R y (X u θ)) :
    distance n y (X u θ) = u ∧ ∀ t, path n y (X u θ) t = X (u*t) θ := by
  obtain ⟨Z,hz,he⟩ := h θ
  have hh := scale_orbit hz u
  have h₁ : (rescaleOrbit u Z 1).1 = X u θ := by
    simp only [rescaleOrbit,mul_one,he]
  have h₂ := hv.eq hh h₁
  constructor
  · rw [distance,velocity,h₂,hh.1]
    simp only [initialSpeed,n.exterior _ hy,Real.sqrt_one,one_mul,norm_smul,Real.norm_eq_abs,
      abs_of_pos hu,direction_unit,mul_one]
  intro t
  rw [path,h₂,rescaleOrbit,he]

theorem OrbitLaw.minimum (h : OrbitLaw n y X) (hu : 0 < u) (hy : ‖y‖ = b)
    (hb : 1 < b) (hr : b < R) (hz : ‖X u θ‖ ≤ b) (hs : SmoothDisk n R) :
    OpticalVariation.distance b y (X u θ) n.n = u := by
  rw [hs.minimum hb.le hr (mem_closedBall_zero_iff.mpr hy.le) (mem_closedBall_zero_iff.mpr hz)]
  exact (h.matching hu (hb.le.trans hy.symm.le)
    ⟨hs.simple,hy.le.trans hr.le,hz.trans hr.le⟩).1

theorem OrbitLaw.density (h : OrbitLaw n y X) (hy : 1 ≤ ‖y‖)
    (hn : ContDiff ℝ 4 n.n) (hv : ValidPair n R y (X u θ))
    (hp : PolarBeam p n y X T r u θ) (hj : JacobiEquation n X u θ) :
    spreading n y (X u θ) = jacobian n X θ u := by
  have hu := hp.start.1.trans_le hp.start.2
  obtain ⟨hd,hm⟩ := h.matching hu hy hv
  obtain ⟨Z,hz,hX⟩ := h θ
  have hc : Continuous (fun v => X v θ) := by
    rw [show (fun v => X v θ) = fun v => (Z v).1 from funext hX]
    exact continuous_iff_continuousAt.mpr fun v => (components hz v).1.continuousAt
  obtain ⟨f,hf⟩ := hj
  have hg := (gauss_regular hn).continuous.comp hc
  have he : FieldAt u (curvature n y (X u θ)) (jacobian n X θ u) := by
    refine ⟨hu,_,_,f,hg.continuousOn,?_,fun s hs => (hf s hs).1,?_,
      hp.start_value 0 ⟨le_rfl,hp.start.1.le⟩,hp.start_derivative hf,rfl⟩
    · intro t
      rw [hv.curvature_eq hn,hm]
      rfl
    intro v hv'
    simpa only [neg_mul] using (hf v hv').2
  rw [spreading,hd]
  exact (field_value he).symm

theorem OrbitLaw.not_base (h : OrbitLaw n y X) (hu : 0 < u) (hy : 1 ≤ ‖y‖)
    (hv : ValidPair n R y (X u θ)) : y ≠ X u θ := by
  have he := (h.matching hu hy hv).1
  intro hf
  have h₁ : ValidPair n R y y := ⟨hv.simple,hv.left,hv.left⟩
  rw [← hf,same_point h₁] at he
  exact hu.ne he

#print axioms OrbitLaw.minimum
#print axioms OrbitLaw.density
end Helmholtz.Simple.Upper.Defect.Cone
end
