import BentBounds
import SmoothApprox

/-!
Appendix A. For each translate in the support of the smoothing
weight we prove the same midpoint test. It passes to the smoothed
function by linearity and positivity. Derivatives of order two
under the integral, and their uniform bounds, are unnecessary.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal ENat
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Mollify

variable {w m f : Fn} {r B C d G : ℝ} {x y a : Plane}

def extended (B : ℝ) (f : Fn) (x : Plane) := f (clip B x)
def regularize (w : Fn) (B : ℝ) (f : Fn) := smoothValue w (extended B f)

theorem extension_cont (hB : 0 < B)
    (hf : ∀ u ∈ Metric.closedBall (0:Plane) B, Positive m f d u) :
    Continuous (extended B f) := by
  have hl : LipschitzWith 2 (clip B) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [dist_eq_norm] using clip_lip hB x y
  apply continuous_iff_continuousAt.mpr
  intro x
  have hx : clip B x ∈ Metric.closedBall (0:Plane) B := by
    simpa [Metric.mem_closedBall] using clip_norm hB x
  exact (hf _ hx).1.first.continuousAt.comp hl.continuous.continuousAt

theorem extension_near (hB : 0 < B) (hx : ‖x‖ < B) :
    extended B f =ᶠ[𝓝 x] f := by
  filter_upwards [continuous_norm.continuousAt.eventually (Iio_mem_nhds hx)] with u hu
  exact congrArg f (clip_small hB (le_of_lt hu))

theorem midpoint_average (hw : LocalWeight w r) (hf : Continuous f)
    {c t : ℝ} (ht : ∀ z, ‖z‖ ≤ r → midpointTest (value f x y a z) c t) :
    midpointTest (value (smoothValue w f) x y a 0) c t := by
  let F := fun (s : ℝ) z => f (arc x y a s-z)
  have hc (s) : Continuous (F s) := hf.comp (by fun_prop)
  have hR : average w (fun z => F t z + F (-t) z) =
      average w (F t) + average w (F (-t)) := by
    unfold _root_.Helmholtz.Concentration.Virial.average
    simp_rw [smul_add]
    exact integral_add (hw.smul_int (hc _)) (hw.smul_int (hc _))
  have hL : average w (fun z => c*t^2 + 2*F 0 z) = c*t^2 + 2*average w (F 0) := by
    have ha : average w (fun z => c*t^2 + 2*F 0 z) =
        average w (fun _ => c*t^2) + 2*average w (F 0) := by
      unfold _root_.Helmholtz.Concentration.Virial.average
      simp_rw [smul_add]
      have h₁ : Continuous (fun _ : Plane => c*t^2) := continuous_const
      have h₂ : Continuous (fun z => 2*F 0 z) := continuous_const.mul (hc 0)
      rw [integral_add (hw.smul_int h₁) (hw.smul_int h₂)]
      congr 1
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      simp only [smul_eq_mul]
      ring
    have hb : average w (fun _ => c*t^2) = c*t^2 := by
      unfold _root_.Helmholtz.Concentration.Virial.average
      simp_rw [smul_eq_mul]
      rw [integral_mul_const,hw.mass,one_mul]
    rw [ha,hb]
  have he : average w (fun z => c*t^2 + 2*F 0 z) ≤ average w (fun z => F t z + F (-t) z) :=
    hw.le (continuous_const.add (continuous_const.mul (hc 0))) ((hc t).add (hc (-t))) ht
  rw [hL,hR] at he
  simpa only [midpointTest,value,sub_zero,smoothValue,F] using he

theorem midpoint_translate (hm : Coefficient m C) (hB : 0 < B)
    (hr : 3*G*((C^2+C^4)*r) ≤ d) (hf : ∀ u ∈ Metric.closedBall (0:Plane) B, Positive m f d u)
    (hg : ∀ u ∈ Metric.closedBall (0:Plane) B, ‖fderiv ℝ f u‖ ≤ G)
    {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ s, |s| ≤ t → ‖arc x y a s‖+r < B ∧ d/4*‖y‖^2 ≤ testLower m d G x y a s)
    (z : Plane) (hz : ‖z‖ ≤ r) :
    midpointTest (value (extended B f) x y a z) (d/4*‖y‖^2) t := by
  refine symmetric_lower (v := velocity (extended B f) x y a z)
    (a := curveSecond (extended B f) x y a z) ht ?_
  intro s hs
  have h₀ := hu s hs
  have hnorm : ‖arc x y a s-z‖ < B :=
    (norm_sub_le _ _).trans_lt ((add_le_add le_rfl hz).trans_lt h₀.1)
  have hx : arc x y a s-z ∈ Metric.closedBall (0:Plane) B := by
    simpa [Metric.mem_closedBall] using hnorm.le
  have he := extension_near (f := f) hB hnorm
  have hp := (hf _ hx).transfer he
  have hG : ‖fderiv ℝ (extended B f) (arc x y a s-z)‖ ≤ G := by
    rw [he.fderiv_eq]
    exact hg _ hx
  have hh := chain (x := x) (y := y) (a := a) (z := z) (t := s) hp.1
  exact ⟨hh.1,hh.2,h₀.2.trans (translated_second hm hr hz hp hG (speedAlong y a s) a)⟩

theorem regularized_positive (hm : Coefficient m C) (hB : 0 < B) (hd : 0 < d)
    (hw : LocalWeight w r) (hw' : ContDiff ℝ ∞ w) (hr : 3*G*((C^2+C^4)*r) ≤ d)
    (hf : ∀ u ∈ Metric.closedBall (0:Plane) B, Positive m f d u)
    (hg : ∀ u ∈ Metric.closedBall (0:Plane) B, ‖fderiv ℝ f u‖ ≤ G) (hx : ‖x‖+r < B) :
    Positive m (regularize w B f) (d/4) x := by
  have hc := extension_cont hB hf
  have hs : ContDiff ℝ ∞ (regularize w B f) := smoothed_smooth hw hw' hc
  have h₂ (u : Plane) := arrival_derivatives ((hs.contDiffAt (x := u)).of_le (by
    have hl (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top
    exact hl 2))
  refine ⟨⟨Eventually.of_forall (fun u => (h₂ u).1.1),(h₂ x).1.2⟩,?_⟩
  intro y
  by_cases hy : y = 0
  · simp [hy,metricHessian]
  rw [← second_metric]
  apply smooth_midpoint hs
  obtain ⟨T,hT,h₀⟩ := time_interval hm hd hx hy G
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), t < T := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)
  filter_upwards [hu,self_mem_nhdsWithin] with t ht ht'
  exact midpoint_average hw hc (midpoint_translate hm hB hr hf hg
    (show 0 < t from ht').le (fun s h => h₀ s (h.trans ht.le)))

#print axioms extension_cont
#print axioms extension_near
#print axioms midpoint_average
#print axioms midpoint_translate
#print axioms regularized_positive

end Helmholtz.Concentration.Shortening.Rounding.Mollify
end
