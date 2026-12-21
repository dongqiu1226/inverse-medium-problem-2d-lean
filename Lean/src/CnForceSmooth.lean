import CnShiftMod
import CnMetric

/-!
Appendix A, lines 2823–2828. The rounded maximum only needs pointwise positivity and differentiability of its first jet. Symmetric differences regularize it without assuming continuity of the second derivative at the patch boundary.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Trace


open Mollify

variable {m f w : Fn} {x y a : Plane} {G d r B ε : ℝ}

theorem shift_lower (hm : modulus m B r ε) (hB : 0 < B)
    (hr : 3*G*ε ≤ d) (hf : ∀ u ∈ Metric.closedBall (0:Plane) B, Positive m f d u)
    (hg : ∀ u ∈ Metric.closedBall (0:Plane) B, ‖fderiv ℝ f u‖ ≤ G)
    {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ s, |s| ≤ t → ‖arc x y a s‖+r < B ∧ d/4*‖y‖^2 ≤ testLower m d G x y a s)
    (z : Plane) (hz : ‖z‖ ≤ r) :
    midpointTest (value (extended B f) x y a z) (d/4*‖y‖^2) t := by
  refine symmetric_lower (v := Mollify.velocity (extended B f) x y a z)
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
  have hh := Mollify.chain (x := x) (y := y) (a := a) (z := z) (t := s) hp.1
  exact ⟨hh.1,hh.2,h₀.2.trans (move_lower hm h₀.1 hr hz hp hG (speedAlong y a s) a)⟩

theorem smooth_positive (hm : modulus m B r ε) (hcont : Continuous (force m)) (hB : 0 < B) (hd : 0 < d)
    (hw : LocalWeight w r) (hw' : ContDiff ℝ ∞ w) (hr : 3*G*ε ≤ d)
    (hf : ∀ u ∈ Metric.closedBall (0:Plane) B, Positive m f d u)
    (hg : ∀ u ∈ Metric.closedBall (0:Plane) B, ‖fderiv ℝ f u‖ ≤ G) (hx : ‖x‖+r < B) :
    Positive m (regularize w B f) (d/4) x := by
  have hc := extension_cont hB hf
  have hs : ContDiff ℝ ∞ (regularize w B f) := smoothed_smooth hw hw' hc
  have h₂ (u : Plane) := arrival_derivatives ((hs.contDiffAt (x := u)).of_le (by
    have hl (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top
    exact hl 2))
  refine ⟨⟨Eventually.of_forall (fun u ↦ (h₂ u).1.1),(h₂ x).1.2⟩,?_⟩
  intro y
  by_cases hy : y = 0
  · simp [hy,metricHessian]
  rw [← second_metric]
  apply smooth_midpoint hs
  obtain ⟨T,hT,h₀⟩ := window hcont hd hx hy G
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), t < T := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)
  filter_upwards [hu,self_mem_nhdsWithin] with t ht ht'
  exact midpoint_average hw hc (shift_lower hm hB hr hf hg
    (show 0 < t from ht').le (fun s h ↦ h₀ s (h.trans ht.le)))

theorem smooth_target {C R : ℝ} (hm : Bounds m C) (hc : ContDiff ℝ 1 m)
    (hR : 0 ≤ R) (hB : R < B) (hd : 0 < d)
    (hf : ∀ x ∈ Metric.closedBall (0:Plane) B, Positive m f d x) :
    ∃ (g : Fn) (δ : ℝ), ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ 0 < δ ∧
      ∀ x : Plane, ‖x‖ ≤ R → Positive m g δ x := by
  have hb := hR.trans_lt hB
  obtain ⟨H,hH,hh⟩ := gradient_max (isCompact_closedBall _ _)
    ⟨0,Metric.mem_closedBall_self hb.le⟩ (gradient_continuous hf)
  have h₀ : 0 < d/(3*H) := by positivity
  have h₁ := force_cont hm hc
  obtain ⟨s,hs,hr,hq⟩ := choose_radius h₁ hB h₀
  obtain ⟨kernel,hω,hω'⟩ := weight_exists hs
  let g := regularize kernel B f
  have h₂ : ContDiff ℝ ∞ g := smoothed_smooth hω hω' (extension_cont hb hf)
  have h₃ : HasCompactSupport (trim R hR g) :=
    compact_zero (R := R+2) (fun _ hx ↦ trim_exterior hR g hx.le)
  refine ⟨trim R hR g,d/4,trim_smooth hR h₂,h₃,by positivity,?_⟩
  intro x hx
  have h₄ : 3*H*(d/(3*H)) ≤ d := by field_simp <;> linarith
  have h₅ : ‖x‖+s < B := by linarith
  exact (smooth_positive hq h₁ hb hd hω hω' h₄ hf hh h₅).transfer (trim_local hR _ hx)

#print axioms shift_lower
#print axioms smooth_positive
#print axioms smooth_target

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
