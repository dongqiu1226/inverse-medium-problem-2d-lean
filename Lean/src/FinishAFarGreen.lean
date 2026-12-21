import FinishAFarCut
import HourDPositive

/-! Test the weak equation for the actual angular superposition
against the compact free point source. The defect term is exactly
the one in the physical volume formula. -/
noncomputable section
namespace Helmholtz.Main.Far
open MeasureTheory Filter Set
open scoped Real Topology ContDiff
open Helmholtz.Radial (Profile)
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.Direct.Cut Helmholtz.Direct.Comparison
open Helmholtz.HourD
open Helmholtz.Concentration.LocalResolvent (lap)
open Helmholtz.Paper.WKB (cutWave freesource freeRay hankelScale negativeHelmholtz)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.WaveWindow.Control (Eligible Contrast freeImage)
open Helmholtz.Paper.SmoothRows (planeWaves)
set_option maxHeartbeats 1600000

variable {H : Profile} {x y : Plane} {k S a : ℝ} {G : Set Medium}
  {D : Operators} {n : Medium}

def size (S : ℝ) := Real.sqrt (∫ _y, (1:ℝ) ∂volDisk S)

theorem size_nonneg (S : ℝ) : 0 ≤ size S := Real.sqrt_nonneg _

theorem local_pair {B : ℝ} {q : Plane → ℂ} (hq : Continuous q)
    (hB : 0 ≤ B) (h : ∀ y, ‖q y‖ ≤ B) (v : Space) :
    Integrable (fun y => q y*v y) (volDisk S) ∧
      ‖∫ y, q y*v y ∂volDisk S‖ ≤ B*size S*‖v‖ := by
  have hi : Integrable (fun y => ‖q y‖^2) (volDisk S) := by
    refine (integrable_const (B^2)).mono' (hq.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (h y) _
  obtain ⟨hj,he⟩ := disk_apply hq.measurable hi v
  have hM : (∫ y, ‖q y‖^2 ∂volDisk S) ≤ (B*size S)^2 := by
    rw [mul_pow,size,Real.sq_sqrt (integral_nonneg (fun _ => zero_le_one)),
      ← integral_const_mul]
    apply integral_mono hi ((integrable_const (1:ℝ)).const_mul _)
    intro y
    rw [mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (h y) _
  refine ⟨hj,le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg hB (size_nonneg S)) (norm_nonneg _))⟩
  rw [mul_pow]
  exact he.trans (mul_le_mul_of_nonneg_right hM (sq_nonneg _))

theorem point_identity (H : Profile) (k : ℝ) (he : Eligible a n) (x y : Plane) (u : ℂ) :
    response H k x y*u -
      (Real.sqrt k:ℂ)*(freqKernel H k (x,y)*(((n y:ℂ)-1)*u)) =
    u*(-lap (test H k x) y - (k:ℂ)^2*(n y:ℂ)*test H k x y) := by
  have hh : ((n y:ℂ)-1)*test H k x y =
      ((n y:ℂ)-1)*(Real.sqrt k:ℂ)*freeKernel H k x y := by
    rcases le_or_gt ‖y‖ (3/2) with hy|hy
    · rw [test,cutWave,inside hy,Complex.ofReal_one,freesource,freeRay,hankelScale,freeKernel]
      ring
    rw [he.2.2 y hy,Complex.ofReal_one,sub_self,zero_mul,zero_mul,zero_mul]
  rw [response,negativeHelmholtz,Pi.one_apply,Complex.ofReal_one,freqKernel]
  change (-lap (test H k x) y - _)*u - _ = _
  linear_combination (k:ℂ)^2*u * hh

theorem exterior_pair (c : ClassicalFacts H) (hp : PhysicalCuts D G S)
    (hn : n ∈ G) (he : Eligible a n) (hk : 0 < k) (hS : 2 ≤ S)
    (hx : 2 ≤ ‖x‖) (g : CircleL2) {P : Resolvent} (hP : Contrast n 1 P)
    (hi : Integrable (fun y => response H k x y*D.V n k g y) (volDisk S)) :
    (∫ y, response H k x y*D.V n k g y ∂volDisk S) =
      (Real.sqrt k:ℂ)*freeImage H S k (P (D.V n k g)) x := by
  have hU := hp.total n hn k hk g
  have ht := (zero_forcing hk hU.2.1 _ (test_smooth c.relations hk hx)
    (test_compact H k x)).2
  obtain ⟨_,_,hr⟩ := row_estimate c.nicholson c.relations (show 0 < S by linarith) hk
  have hj := (hr x (P (D.V n k g))).1
  rw [freeImage,← integral_const_mul,← sub_eq_zero,← integral_sub hi (hj.const_mul _),
    volDisk,← integral_indicator (show MeasurableSet (ball S) from
      Metric.isOpen_ball.measurableSet)]
  refine Eq.trans (integral_congr_ae ?_) ht
  filter_upwards [hp.cut _ hn _ hk g,hP (D.V n k g)] with y hy hz
  simp only [Pi.zero_apply,zero_mul,sub_zero]
  by_cases h : y ∈ ball S
  · rw [indicator_of_mem h,hz,hy,indicator_of_mem h,Pi.one_apply,Complex.ofReal_one]
    exact point_identity H k he x y _
  rw [indicator_of_notMem h]
  have hy' : 7/4 < ‖y‖ := by
    have := le_of_not_gt (mt mem_ball.mpr h)
    linarith
  have hn' := beyond_response H k x hy'
  rw [response,negativeHelmholtz,Pi.one_apply,Complex.ofReal_one,
    (beyond H k x hy').eq_of_nhds] at hn'
  change -lap (test H k x) y - (k:ℂ)^2*1*0 = 0 at hn'
  rw [(beyond H k x hy').eq_of_nhds]
  simpa using (congrArg (synthesisValue (D.U n k) g y * ·) hn').symm

#print axioms exterior_pair
end Helmholtz.Main.Far
end
