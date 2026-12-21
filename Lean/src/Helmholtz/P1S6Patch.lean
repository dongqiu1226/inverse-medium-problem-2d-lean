import Mathlib.Analysis.Calculus.ParametricIntegral
import Helmholtz.P1S6Propagation

/-! Section 6. Smooth compact strip cutoffs and directional derivatives. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

structure Patch (w : ℝ × ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ w
  compact : HasCompactSupport w

def dx (w : ℝ × ℝ → ℂ) (z : ℝ × ℝ) := fderiv ℝ w z (1,0)
def dy (w : ℝ × ℝ → ℂ) (z : ℝ × ℝ) := fderiv ℝ w z (0,1)

variable {w : ℝ × ℝ → ℂ}

theorem Patch.px (hw : Patch w) : Patch (dx w) :=
  ⟨(hw.smooth.fderiv_right (m:=∞) le_rfl).clm_apply contDiff_const,
    hw.compact.fderiv_apply _ _⟩

theorem Patch.py (hw : Patch w) : Patch (dy w) :=
  ⟨(hw.smooth.fderiv_right (m:=∞) le_rfl).clm_apply contDiff_const,
    hw.compact.fderiv_apply _ _⟩

theorem Patch.lineX (hw : Patch w) (y : ℝ) : Test (fun x => w (x,y)) := by
  refine ⟨hw.smooth.comp (contDiff_id.prodMk contDiff_const),?_⟩
  apply HasCompactSupport.of_support_subset_isCompact
    ((show IsCompact (tsupport w) from hw.compact).image continuous_fst)
  exact fun x hx => ⟨(x,y),subset_tsupport _ hx,rfl⟩

theorem Patch.lineY (hw : Patch w) (x : ℝ) : Test (fun y => w (x,y)) := by
  refine ⟨hw.smooth.comp (contDiff_const.prodMk contDiff_id),?_⟩
  apply HasCompactSupport.of_support_subset_isCompact
    ((show IsCompact (tsupport w) from hw.compact).image continuous_snd)
  exact fun y hy => ⟨(x,y),subset_tsupport _ hy,rfl⟩

theorem Patch.derivX (hw : Patch w) (y : ℝ) :
    deriv (fun x => w (x,y)) = fun x => dx w (x,y) :=
  funext (fun x => ((hw.smooth.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))).deriv)

theorem Patch.derivY (hw : Patch w) (x : ℝ) :
    deriv (fun y => w (x,y)) = fun y => dy w (x,y) :=
  funext (fun y => ((hw.smooth.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))).deriv)

theorem Patch.mirror (hw : Patch w) : Patch (fun z : ℝ × ℝ => w (z.2,z.1)) := by
  refine ⟨hw.smooth.comp (contDiff_snd.prodMk contDiff_fst),?_⟩
  apply HasCompactSupport.of_support_subset_isCompact
    ((show IsCompact (tsupport w) from hw.compact).image (continuous_snd.prodMk continuous_fst))
  exact fun z hz => ⟨(z.2,z.1),subset_tsupport _ hz,rfl⟩

theorem Patch.weight (hw : Patch w) {v : ℝ × ℝ → ℂ} (hv : ContDiff ℝ ∞ v) :
    Patch (fun z => v z * w z) :=
  ⟨hv.mul hw.smooth,hw.compact.mul_left⟩

#print axioms Patch.px
#print axioms Patch.py
#print axioms Patch.lineX
#print axioms Patch.lineY
#print axioms Patch.derivX
#print axioms Patch.derivY
#print axioms Patch.mirror
#print axioms Patch.weight
end Helmholtz.Instability.P1Strip
