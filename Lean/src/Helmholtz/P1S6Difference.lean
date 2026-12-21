import Helmholtz.P1S6Agrees

/-! Section 6. Taking a difference across two homologous source patches.
The Helmholtz source cancels before any propagation estimate is applied. -/
noncomputable section
open scoped ContDiff Real FourierTransform
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def diff (u v : ℝ × ℝ → ℂ) (z : ℝ × ℝ) := u z - v z

variable {u v : ℝ × ℝ → ℂ} {ψ χ : ℝ → ℂ} {C D : ℝ}

theorem combine_one (u v : ℝ × ℝ → ℂ) : combine 1 u v = diff u v := by
  funext z
  simp [combine,diff]

theorem Patch.diff_patch (hu : Patch u) (hv : Patch v) : Patch (diff u v) :=
  ⟨hu.smooth.sub hv.smooth,hu.compact.sub hv.compact⟩

theorem Patch.diff_dy (hu : Patch u) (hv : Patch v) : dy (diff u v) = diff (dy u) (dy v) := by
  rw [← combine_one,hu.combine_dy hv,combine_one]

theorem Patch.diff_dx (hu : Patch u) (hv : Patch v) : dx (diff u v) = diff (dx u) (dx v) := by
  rw [← combine_one,hu.combine_dx hv,combine_one]

theorem Patch.diff_helm (hu : Patch u) (hv : Patch v) (q : ℝ) :
    helm q (diff u v) = diff (helm q u) (helm q v) := by
  rw [(hu.diff_patch hv).helm_eq,hu.diff_dy hv,hu.py.diff_dy hv.py,
    hu.diff_dx hv,hu.px.diff_dx hv.px, hu.helm_eq,hv.helm_eq]
  funext z
  unfold diff
  ring

theorem Patch.diff_leak (hu : Patch u) (hv : Patch v) (hψ : Test ψ) (a b κ y : ℝ) :
    leakage a b κ (traceX ψ (diff u v) y) ≤
      leakage a b κ (traceX ψ u y) + leakage a b κ (traceX ψ v y) := by
  have had := ((hu.diff_patch hv).trace_test hψ y).transform_integrable.norm
  have ha := (hu.trace_test hψ y).transform_integrable.norm
  have hb := (hv.trace_test hψ y).transform_integrable.norm
  unfold leakage
  rw [← integral_add ha.integrableOn hb.integrableOn]
  refine integral_mono had.integrableOn (ha.integrableOn.add hb.integrableOn) (fun r => ?_)
  simp only [trace_transform,row,diff]
  rw [slice_sub _ hψ (hu.lineX y).smooth.continuous (hv.lineX y).smooth.continuous]
  exact norm_sub_le _ _

theorem OnStrip.diff_le (hu : OnStrip ψ χ u C) (hv : OnStrip ψ χ v D) :
    OnStrip ψ χ (diff u v) (C+D) :=
  fun x hx t ht y hy => (norm_sub_le _ _).trans (add_le_add
    (hu x hx t ht y hy) (hv x hx t ht y hy))

theorem BackStrip.diff_le (hu : BackStrip ψ χ u C) (hv : BackStrip ψ χ v D) :
    BackStrip ψ χ (diff u v) (C+D) :=
  fun x hx t ht y hy => (norm_sub_le _ _).trans (add_le_add
    (hu x hx t ht y hy) (hv x hx t ht y hy))

theorem OnSection.diff_le (hu : OnSection ψ χ u C) (hv : OnSection ψ χ v D) :
    OnSection ψ χ (diff u v) (C+D) :=
  fun x hx y hy => (norm_sub_le _ _).trans (add_le_add (hu x hx y hy) (hv x hx y hy))

#print axioms combine_one
#print axioms Patch.diff_patch
#print axioms Patch.diff_dy
#print axioms Patch.diff_dx
#print axioms Patch.diff_helm
#print axioms Patch.diff_leak
#print axioms OnStrip.diff_le
#print axioms BackStrip.diff_le
#print axioms OnSection.diff_le
end Helmholtz.Instability.P1Strip
