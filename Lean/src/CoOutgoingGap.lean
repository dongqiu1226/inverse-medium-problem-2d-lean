import CoOutgoingBox

/-! Paper 4.3, line 929. The same proof works for incoming and outgoing
sources. A directional gap at a point excludes a zero Fréchet derivative. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal ComplexConjugate ContDiff
namespace Helmholtz.Paper.Window
open Helmholtz.Concentration Helmholtz.Paper.WKB
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

variable {R r B a b σ : ℝ}

theorem line_nonzero {φ : Plane → ℝ} {y w : Plane} {v : ℝ}
    (hd : DifferentiableAt ℝ φ y) (hv : 0 < v)
    (hl : HasDerivAt (fun t : ℝ ↦ φ (y+t • w)) v 0) : fderiv ℝ φ y ≠ 0 := by
  let l : ℝ → Plane := fun t ↦ y + t • w
  have h₀ : l 0 = y := by simp [l]
  have h₁ : HasDerivAt l w 0 := by
    simpa only [l,one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add y)
  have h₂ : HasFDerivAt φ (fderiv ℝ φ y) (l 0) := by
    rw [h₀]
    exact hd.hasFDerivAt
  have he := hl.unique (h₂.comp_hasDerivAt (0:ℝ) h₁)
  intro h
  rw [h,ContinuousLinearMap.zero_apply] at he
  exact hv.ne' he

theorem ray_nonzero (hσ : |σ| = 1) (hs : R < r) (ha : 0 < a) :
    ∀ z ∈ rayGraph R r B a b σ, fderiv ℝ (radialPhase σ z.1) z.2 ≠ 0 := by
  rintro ⟨p,y⟩ h
  have hx : ‖viewer p‖ ≤ R := by simpa [viewer] using h.1.1.2.2.1
  have hr := (norm_nonneg _).trans hx
  have he : a ≤ energyAt p := h.1.1.2.1.1
  have hy : r ≤ ‖y‖ := h.2.1
  have ho : 0 ≤ σ * inner ℝ y (momentum p) := h.2.2
  obtain ⟨w,hw,v,hv,hv'⟩ := free_phase_gap hσ (Real.sqrt_pos.mpr ha)
    (Real.sqrt_le_sqrt he) hx hy hs ho
  have hl : 0 < r-R := sub_pos.mpr hs
  have hp : 0 < r := hr.trans_lt hs
  apply line_nonzero ((ray_smooth hs ha).slice h |>.differentiableAt (by simp))
    (lt_of_lt_of_le (by positivity) hv') hv

def radialDistance (p : RayParam) (y : Plane) := Real.sqrt (energyAt p) * ‖y-viewer p‖

theorem distance_pos (hs : R < r) (ha : 0 < a) {p : RayParam} {y : Plane}
    (hz : (p,y) ∈ rayGraph R r B a b σ) :
    0 < radialDistance p y :=
  mul_pos (Real.sqrt_pos.mpr (ha.trans_le hz.1.1.2.1.1))
    (norm_pos_iff.mpr (viewer_ne hs hz))

#print axioms line_nonzero
#print axioms ray_nonzero
#print axioms distance_pos
end Helmholtz.Paper.Window
end
