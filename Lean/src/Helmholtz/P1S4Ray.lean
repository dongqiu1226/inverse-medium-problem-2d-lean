import Helmholtz.P1S4Embed
import Helmholtz.P1S4RowLip
import Helmholtz.P1S4BundleBound

/-! Lemma 4.2, lines 895–898, C. A smooth family of actual L²
representers of the compact momentum cutoff, with all Fourier
normalizations fixed by Plancherel. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Mean Helmholtz.P1S4Rows
open scoped ComplexConjugate ContDiff
namespace Helmholtz.P1S4Embed

variable {r : ℝ}

def map (hr : 0 < r) : C(↑(Ball r),ℂ) →L[ℝ] State := by
  let f : C(↑(Ball r),ℂ) →ₗ[ℝ] State :=
    { toFun := image
      map_add' := image_add
      map_smul' := image_smul }
  exact f.mkContinuous _ (image_norm hr)

def ray (hr : 0 < r) : C(↑(Ball r),ℂ) →L[ℝ] State :=
  ((Lp.fourierTransformₗᵢ Plane ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    |>.restrictScalars ℝ).comp (map hr)

theorem ray_eq (hr : 0 < r) (v : C(↑(Ball r),ℂ)) :
    𝓕 (ray hr v) = image v :=
  (Lp.fourierTransformₗᵢ Plane ℂ).apply_symm_apply (image v)

theorem ray_norm (hr : 0 < r) : ‖ray hr‖ ≤ r*Real.sqrt unitArea := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [← Lp.norm_fourier_eq,ray_eq]
  exact image_norm hr v

theorem pair_ray (hr : 0 < r) (v : C(↑(Ball r),ℂ)) (f : State) :
    inner ℂ (ray hr v) f = ∫ ξ, conj (extend v ξ) * (𝓕 f : State) ξ := by
  rw [← Lp.inner_fourier_eq,ray_eq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [image_ae v] with ξ hξ
  rw [hξ]
  simp [RCLike.inner_apply,mul_comm]

theorem smooth_value {b : Pair → ℂ} (hb : ContDiff ℝ ∞ b) (h : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (P1S4Rows.value b h)) := by
  have hi : ContDiff ℝ ∞ (fun p : Pair => inner ℝ p.1 p.2) :=
    contDiff_fst.inner ℝ contDiff_snd
  change ContDiff ℝ ∞ (fun p : Pair => P1S4Rows.value b h p.1 p.2)
  unfold P1S4Rows.value
  simp only [P1S4Mode.mode_eq]
  refine ContDiff.mul ?_ (hb.comp (show ContDiff ℝ ∞
    (fun p : Pair => (p.1,(2*Real.pi*h) • p.2)) by fun_prop))
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hi)).mul contDiff_const).cexp

def row {b : Pair → ℂ} (hb : ContDiff ℝ ∞ b) (h : ℝ) (hr : 0 < r) : Plane → State :=
  ray hr ∘ P1S4Bundle.bundle (Ball r) (P1S4Rows.value b h) (smooth_value hb h).continuous

theorem smooth_row {b : Pair → ℂ} (hb : ContDiff ℝ ∞ b) (h : ℝ) (hr : 0 < r) :
    ContDiff ℝ ∞ (row hb h hr) :=
  (ray hr).contDiff.comp (P1S4Bundle.smooth (smooth_value hb h))

theorem represent {b : Pair → ℂ} {C R h : ℝ} (hb : Budget b C R) (hh : 0 < h)
    (x : Plane) (f : State) :
    inner ℂ (row hb.smooth h (div_pos hb.radius hh) x) f = series b h f x := by
  rw [row,Function.comp_apply,pair_ray,series]
  apply integral_congr_ae
  filter_upwards with ξ
  by_cases hξ : ξ ∈ Ball (R/h)
  · simp only [extend,dif_pos hξ,P1S4Bundle.bundle_apply,starRingEnd_self_apply]
  · simp only [extend,dif_neg hξ,hb.vanish hh x ξ hξ,map_zero]

#print axioms ray_eq
#print axioms ray_norm
#print axioms pair_ray
#print axioms smooth_value
#print axioms smooth_row
#print axioms represent
end Helmholtz.P1S4Embed
end
