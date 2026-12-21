import HourBFan

/-! Recover the principal beam coefficient and the normalization of
the angular Jacobi field from the very same polar chart. There is no
independent assumption on the amplitude of the boundary Green field. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect
open Helmholtz.Data (Medium Plane)
open Helmholtz.Paper.WKB
open Helmholtz.Simple.OpticalWKB (angular leading)
open Helmholtz.Simple.FiniteMorse.RealArc (JacobiOn)
open Helmholtz.P1S5Flow.Perturb (rayAmplitudeE)
open Helmholtz.WFB1.Rays (gauss)
open MeasureTheory Set Filter Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 2000000

variable {n : Medium} {p : Beam} {X : ChartMap}
    {y : Plane} {u T r θ J : ℝ} {f : ℝ → ℝ}

def jacobian (n : Medium) (X : ChartMap) (θ t : ℝ) := angularDensity n.n X t θ

def JacobiEquation (n : Medium) (X : ChartMap) (u θ : ℝ) :=
  ∃ f : ℝ → ℝ, JacobiOn (gauss n ∘ (fun t ↦ X t θ)) (jacobian n X θ) f u

theorem PolarBeam.start_value (h : PolarBeam p n y X T r u θ) :
    ∀ t ∈ Icc (0:ℝ) r, jacobian n X θ t = t := by
  intro t ht
  rcases ht.1.eq_or_lt with h₀|h₀
  · subst t
    have he : X 0 = fun _ ↦ y := funext fun α ↦ (h.fan α).2.1
    simp [jacobian,angularDensity,angular,he]
  have hs := ht.2.trans (h.start.2)
  have hd : 1+t < ‖y‖ := by linarith [ht.2,h.clear]
  exact (h.fan.collar n.exterior ⟨h₀,hs.trans_lt h.endTime⟩ hd θ).agree.point

theorem PolarBeam.start_derivative (h : PolarBeam p n y X T r u θ)
    (hf : JacobiOn (gauss n ∘ (fun t ↦ X t θ)) (jacobian n X θ) f u) : f 0 = 1 := by
  have hz : (0:ℝ) ∈ Icc (0:ℝ) r := ⟨le_rfl,h.start.1.le⟩
  have hh := uniqueDiffOn_Icc h.start.1 0 hz
  have hd : HasDerivWithinAt (jacobian n X θ) 1 (Icc 0 r) 0 :=
    (hasDerivAt_id' (0:ℝ)).hasDerivWithinAt.congr_of_mem h.start_value hz
  exact ((hf 0 ⟨le_rfl,h.start.1.le.trans h.start.2⟩).1.hasDerivWithinAt.derivWithin hh).symm.trans
    (hd.derivWithin hh)

theorem PolarBeam.amplitude (h : PolarBeam p n y X T r u θ) :
    p.a (X u θ) = (Real.sqrt (8*π*jacobian n X θ u))⁻¹ := by
  refine h.first.point.trans ?_
  rw [jacobian,Real.sqrt_mul (by positivity : 0 ≤ 8*π),mul_inv] <;> rfl

theorem PolarBeam.amplitude_lower (h : PolarBeam p n y X T r u θ)
    (hj : jacobian n X θ u ≤ J) :
    (Real.sqrt (8*π*J))⁻¹ ≤ p.a (X u θ) := by
  have hp : 0 < jacobian n X θ u :=
    h.fan.positive n.exterior h.start h.endTime h.clear h.nonzero
  rw [h.amplitude]
  have hJ := hp.trans_le hj
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hj (by positivity)))

theorem PolarBeam.normalized_amplitude (h : PolarBeam p n y X T r u θ)
    (hj : JacobiEquation n X u θ) : rayAmplitudeE n u (p.a (X u θ)) := by
  obtain ⟨f,hf⟩ := hj
  exact ⟨fun t ↦ X t θ,jacobian n X θ,f,hf,
    h.start_value 0 ⟨le_rfl,h.start.1.le⟩,h.start_derivative hf,h.amplitude⟩

#print axioms PolarBeam.normalized_amplitude
#print axioms PolarBeam.amplitude_lower
end Helmholtz.Simple.Upper.Defect
end
