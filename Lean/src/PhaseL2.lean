import OpticalContinuity
import BoundaryPhase

/- Lens data on the full arclength square. All four edges and the
diagonal are included. This identifies the extended nonnegative
integral with an ordinary finite real L² energy. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Lines.Endpoint
open CircleChart

open Virial BTwo
open scoped ENNReal

theorem point_continuous (R : ℝ) : Continuous (circlePoint R) := by
  have he : circlePoint R = fun u => Moments.point (xcoord R u) (ycoord R u) := by
    funext u
    rw [circlePoint,Moments.point_eq]
  rw [he]
  unfold Moments.point xcoord ycoord
  fun_prop

def circularDistance (m : Plane → ℝ) (uv : ℝ × ℝ) : ℝ :=
  optical m (circlePoint (1/3) uv.1) (circlePoint (1/3) uv.2)

theorem circular_transit (f : Plane → ℝ) (a : ℝ) (uv : ℝ × ℝ) :
    circularDistance (medium f a) uv =
      transit f a (circlePoint (1/3) uv.1) (circlePoint (1/3) uv.2) := by
  unfold circularDistance optical transit
  rw [distance_eq,← medium_eq]

set_option maxHeartbeats 1500000 in
theorem circular_continuous {g : Plane → ℝ} (hg : ContDiff ℝ 2 g)
    (hs : tsupport g ⊆ K)
    (hj : ∀ i : ℕ, i ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ i g z‖ ≤ 1/2000) :
    Continuous (circularDistance (fun z => 1+g z)) := by
  obtain ⟨hm,_,_,_,_,ho⟩ := small_optics hg hs hj
  obtain ⟨_,h₀,h₁,_,_,hf,hD⟩ := small_control hg hj
  have h := optical_continuous hm ho h₀ h₁ hf hD
  let p := fun uv : ℝ × ℝ => (circlePoint (1/3) uv.1, circlePoint (1/3) uv.2)
  have hp : Continuous p :=
    ((point_continuous _).comp continuous_fst).prodMk
      ((point_continuous _).comp continuous_snd)
  have hi (uv : ℝ × ℝ) : p uv ∈ K ×ˢ K :=
    ⟨endpoints_in_disk _,endpoints_in_disk _⟩
  have hcomp := h.comp' (s := Set.univ) hp.continuousOn (fun uv _ => hi uv)
  exact continuousOn_univ.mp hcomp

theorem phase_regular {f : Plane → ℝ} {a : ℝ}
    (hp : Continuous (circularDistance (medium f a)))
    (hn : Continuous (circularDistance (medium f (-a)))) (k : ℝ) :
    Continuous (phaseGap f a k) := by
  have hc : Continuous phase :=
    continuous_iff_continuousAt.mpr fun r => (phase_deriv r).continuousAt
  have he : phaseGap f a k = fun uv =>
      phase (k*circularDistance (medium f a) uv) -
      phase (k*circularDistance (medium f (-a)) uv) := by
    funext uv
    simp only [phaseGap,circular_transit]
  rw [he]
  exact (hc.comp (continuous_const.mul hp)).sub (hc.comp (continuous_const.mul hn))

theorem arcSquare_compact : IsCompact arcSquare := by
  rw [arcSquare_eq]
  exact isCompact_Icc.prod isCompact_Icc

def realPhaseEnergy (f : Plane → ℝ) (a k : ℝ) :=
  ∫ uv in arcSquare, ‖phaseGap f a k uv‖^2

theorem measured_phase {f : Plane → ℝ} {a k : ℝ}
    (h : Continuous (phaseGap f a k)) :
    IntegrableOn (fun uv => ‖phaseGap f a k uv‖^2) arcSquare ∧
    realPhaseEnergy f a k = (phaseEnergy f a k).toReal := by
  refine ⟨(h.norm.pow 2).continuousOn.integrableOn_compact arcSquare_compact,?_⟩
  exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun uv =>
    sq_nonneg ‖phaseGap f a k uv‖) (h.norm.pow 2).aestronglyMeasurable

theorem phase_to_real {f : Plane → ℝ} {a k D : ℝ}
    (h : Continuous (phaseGap f a k)) (hd : 0 ≤ D)
    (hb : phaseEnergy f a k ≤ ENNReal.ofReal D) :
    realPhaseEnergy f a k ≤ D := by
  rw [(measured_phase h).2]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hd)

#print axioms point_continuous
#print axioms circular_transit
#print axioms circular_continuous
#print axioms phase_regular
#print axioms arcSquare_compact
#print axioms measured_phase
#print axioms phase_to_real
end Helmholtz.Concentration.Lines.Endpoint
end
