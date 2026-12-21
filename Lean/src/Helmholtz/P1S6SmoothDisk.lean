import Helmholtz.P1S6Disk
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-! Lemma 6.3, lines 2513–2555. Class C. Density of restrictions of globally smooth functions on the measurement disk. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

abbrev SmoothPlane := {f : C(ℂ,ℂ) // ContDiff ℝ ∞ f}

def projectSmooth (f : SmoothPlane) := embed area (f.val.comp coordinates)

theorem smooth_dense : DenseRange projectSmooth := by
  let T : C(ℂ,ℂ) → C(Disk,ℂ) := fun f => f.comp coordinates
  have h : Function.Surjective T := fun f => f.exists_extension coord_embed
  have hd : DenseRange (Subtype.val : SmoothPlane → C(ℂ,ℂ)) :=
    denseRange_subtype_val.mpr ContinuousMap.dense_setOfPred_contDiff
  exact disk_dense.comp (h.denseRange.comp hd (ContinuousMap.continuous_precomp coordinates))
    (embed area).continuous

def collar : ContDiffBump (0:ℂ) := ⟨2,4,by norm_num,by norm_num⟩

def collarValue : C(Disk,ℂ) :=
  ⟨fun y => (collar (coordinates y) : ℂ), Complex.continuous_ofReal.comp
    (collar.continuous.comp coordinates.continuous)⟩

theorem positive_collar : ∀ᵐ y ∂area, collarValue y ≠ 0 := by
  have h : ∀ᵐ z ∂Measure.map coordinates area, z ∉ Metric.sphere (0:ℂ) 4 := by
    rw [coord_area]
    exact ae_restrict_of_ae (ae_iff.mpr (by
      simpa only [not_not, Set.ofPred_mem_eq] using Measure.addHaar_sphere volume (0:ℂ) 4))
  filter_upwards [ae_of_ae_map coordinates.continuous.aemeasurable h] with y hy
  have hlt : dist (coordinates y) (0:ℂ) < 4 := lt_of_le_of_ne y.property hy
  exact Complex.ofReal_ne_zero.mpr (collar.pos_of_mem_ball hlt).ne'

#print axioms smooth_dense
#print axioms positive_collar
end Helmholtz.Instability.P1HS

