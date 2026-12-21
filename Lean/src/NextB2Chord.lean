import NextB2Interpolation
import NextB1ActualTube

/-! Every subsegment is the normalized path joining its own
endpoints, even if these coincide. Comparison against the Euclidean
chord gives the geometric constant for both Riesz rows. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.OpticalVariation (disk length spd competitor seg)
open Helmholtz.Simple.Rigidity (disk_chord)
open Helmholtz.Convexity (solution components)
open Helmholtz.Concentration (chord)
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 2700000

variable {a : Medium} {s : Survey} {R H : ℝ} {x y : Plane} {q : EndsE}

theorem compare_segment (d : SmoothDisk a R) (hR : s.b < R)
    (hn : ∀ z, a.n z ≤ H) (hx : x ∈ disk s.b) (hy : y ∈ disk s.b) :
    Boundary.distance a x y ≤ Real.sqrt H*‖y-x‖ := by
  rw [← d.minimum (s.hd.trans s.hb).le hR hx hy]
  refine (competitor (disk_chord hx hy) a.n).trans ?_
  calc
    length a.n (chord x y) = ∫ t in (0:ℝ)..1, Real.sqrt (a.n (chord x y t))*‖y-x‖ := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro t ht
      dsimp only
      rw [spd]
      exact congrArg (fun v : Plane => Real.sqrt (a.n (chord x y t))*‖v‖)
        (Helmholtz.Concentration.BTwo.chord_velocity x y ht)
    _ ≤ ∫ _ in (0:ℝ)..1, Real.sqrt H*‖y-x‖ := by
      have h : Continuous (fun t => Real.sqrt (a.n (chord x y t))*‖y-x‖) :=
        (a.cont.comp (show Continuous (chord x y) by unfold chord; fun_prop)).sqrt.mul
          continuous_const
      exact intervalIntegral.integral_mono_on zero_le_one (h.intervalIntegrable _ _)
        intervalIntegrable_const (fun z _ =>
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hn _)) (norm_nonneg _))
    _ = _ := by simp

theorem subsegment_speed (f : flight a s.b q) (d : SmoothDisk a R) (hR : s.b < R)
    {u t : ℝ} (hu : u ∈ Icc 0 (actualExit s.b a q))
    (ht : t ∈ Icc 0 (actualExit s.b a q)) :
    Boundary.distance a (rayE s a q u) (rayE s a q t) = |t-u| := by
  let Z := actualFlow s.b a q
  have hi (r : ℝ) (hr : r ∈ Icc 0 (actualExit s.b a q)) : ‖(Z r).1‖ ≤ R := by
    have hc := f.resident (s.hd.trans s.hb) (show r/actualExit s.b a q ∈ seg from
      ⟨div_nonneg hr.1 f.positive.le,(div_le_one f.positive).mpr hr.2⟩)
    unfold normalized at hc
    rw [mul_div_cancel₀ _ f.positive.ne'] at hc
    exact (mem_closedBall_zero_iff.mp hc).trans hR.le
  have hv : ValidPair a R (Z u).1 (Z t).1 := ⟨d.simple,hi _ hu,hi _ ht⟩
  have hshift : solution a (Z u).1 (Z u).2 (fun r => Z (u+r)) := by
    refine ⟨by simp,?_⟩
    intro r
    simpa only [Function.comp_def,one_smul,Z] using
      (f.start.2 (u+r)).scomp r ((hasDerivAt_id' r).const_add u)
  have hz := scale_orbit hshift (t-u)
  have he := hv.eq hz (by simp [rescaleOrbit])
  have h₀ := congrArg Prod.snd hz.1
  have he' := congrArg Real.sqrt (f.2.2.2.2 u hu)
  rw [Real.sqrt_mul (a.pos _).le,Real.sqrt_sq (norm_nonneg _),Real.sqrt_one] at he'
  change Real.sqrt (a.n (Z u).1) * ‖(link a (Z u).1 (Z t).1 0).2‖ = _
  rw [he,h₀,norm_smul,Real.norm_eq_abs,mul_left_comm]
  exact congrArg (|t-u| * ·) he' |>.trans (mul_one _)

theorem incoming_chords (d : SmoothDisk a R) (hR : s.b < R)
    (hn : ∀ z, a.n z ≤ H) :
    ∀ᵐ q ∂incomingMeasure s.b, ChordE (rayE s a q) (actualExit s.b a q) (Real.sqrt H) := by
  filter_upwards [ae_window s.b] with q hq
  have hb := s.hd.trans s.hb
  have f : flight a s.b q := all_flights hb (smaller d.simple hb.le hR.le) q.1 hq.2
  have hi (r : ℝ) (hr : r ∈ Icc 0 (actualExit s.b a q)) : rayE s a q r ∈ disk s.b := by
    have hc := f.resident hb (show r/actualExit s.b a q ∈ seg from
      ⟨div_nonneg hr.1 f.positive.le,(div_le_one f.positive).mpr hr.2⟩)
    unfold normalized at hc
    rw [mul_div_cancel₀ _ f.positive.ne'] at hc
    exact hc
  refine ⟨f.positive.le,?_,?_⟩
  · exact (show Continuous (rayE s a q) from continuous_iff_continuousAt.mpr
      fun r => (components f.start r).1.continuousAt).continuousOn
  intro t ht u hu
  rw [← subsegment_speed f d hR hu ht]
  exact compare_segment d hR hn (hi u hu) (hi t ht)

end Helmholtz.Simple.Upper.HalfOrder
end
