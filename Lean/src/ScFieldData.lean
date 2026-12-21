import ScBandAction
import CoFieldGain

/-!
Lemma 4.7, lines 1110–1123. At C=I the two spatial
multipliers are λ. The square roots in the density cancel
the denominator of F, prior to taking any norm.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


def planeMask (l : Plane → ℝ) : Mask := (l,0)

def inputRows (h : ℝ) (κ : SpatialKernel) (l m n : Plane → ℝ)
    (u v : ResolvingRows) : FieldPair :=
  maskPair h κ (planeMask l,planeMask l) m n u v

def interaction (r s : RowFamily) (v : Signal) :=
  ∫ x : Plane, v x • angularPair (r x) (s x)

def fieldData (u w : ResolvingRows) (v : Signal) (k : ℝ) := interaction (u k) (w k) v

def dataError (u w : ResolvingRows) (v : Signal) (k : ℝ) :=
  k^(3/2:ℝ) * ‖fieldData u w v k‖

def contrastInput (m n : Plane → ℝ) (F v : Signal) : Prop :=
  ∀ᵐ x ∂(volume : Measure Plane), F x = v x / ((Real.sqrt (m x*n x):ℝ):ℂ)

theorem angular_scalars (a b : ℝ) (r s : CircleL2) :
    angularPair (a • r) (b • s) = ((a*b:ℝ):ℂ) • angularPair r s := by
  have hs (c : ℝ) (v : CircleL2) : c • v = (c:ℂ) • v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c v,Lp.coeFn_smul (c:ℂ) v] with z hz hw
    rw [hz,hw,Pi.smul_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul]
  have he (x y : CircleL2) :
      inner ℂ (tensorVector x y) (tensorVector (a • r) (b • s) -
        ((a*b:ℝ):ℂ) • tensorVector r s) = 0 := by
    rw [inner_sub_right,tensor_inner,inner_smul_right,tensor_inner,
      hs a r, hs b s,
      inner_smul_right,inner_smul_right]
    push_cast
    ring
  have hu : tensorVector (a • r) (b • s) = ((a*b:ℝ):ℂ) • tensorVector r s := by
    apply sub_eq_zero.mp
    refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
    rw [inner_sub_left,inner_smul_left,he,he]
    simp
  rw [angularPair,angularPair,hu,smul_comm]

theorem plane_mask_row (h : ℝ) (κ : SpatialKernel) (l m : Plane → ℝ)
    (u : ResolvingRows) (E : ℝ) (x : Plane) :
    maskRow h κ (planeMask l) m u E x =
      (l x * Real.sqrt (m x)) • u (Real.sqrt E/h) x := by
  have hz (y : Plane) : left h κ 0 x y = 0 := by simp [left]
  simp [maskRow,planeMask,applyMask,rightRow,hz,weighted,mul_smul]

variable {a b h D : ℝ} {m n l : Plane → ℝ} {F v : Signal}
variable {u w : ResolvingRows} {κ : SpatialKernel} {χ : ℝ → ℝ}

theorem cancel_pair (hm : ∀ x, 0 < m x) (hn : ∀ x, 0 < n x)
    (hf : contrastInput m n F v) (hl : ∀ᵐ x ∂(volume : Measure Plane), v x ≠ 0 → l x = 1)
    (χ : ℝ → ℝ) (h : ℝ) (κ : SpatialKernel) (u w : ResolvingRows) (E : ℝ) :
    rowIntegral F (bandProfile χ (inputRows h κ l m n u w)) E =
      (χ E:ℂ) • fieldData u w v (Real.sqrt E/h) := by
  rw [fieldData,interaction,← integral_smul]
  unfold rowIntegral
  apply integral_congr_ae
  filter_upwards [hf,hl] with x hx hx'
  simp only [bandProfile,inputRows,maskPair,plane_mask_row,angular_scalars,hx]
  by_cases hv : v x = 0
  · simp [hv]
  have hp : (Real.sqrt (m x*n x):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (hm x) (hn x))).ne'
  rw [hx' hv,one_mul,one_mul,← Real.sqrt_mul (hm x).le]
  rw [smul_smul,smul_smul,smul_smul]
  congr 1
  field_simp [hp] <;> ring


theorem input_identity (hm : ∀ x, 0 < m x) (hn : ∀ x, 0 < n x)
    (hf : contrastInput m n F v) (hl : ∀ᵐ x ∂(volume : Measure Plane), v x ≠ 0 → l x = 1)
    {S : Set Plane} (hs : IsCompact S) (hv : ∀ᵐ x ∂(volume : Measure Plane), x ∉ S → v x = 0)
    {N : Signal →L[ℂ] BandData a b}
    (hN : measuresRows χ (inputRows h κ l m n u w) N)
    (hc : Continuous (bandProfile χ (inputRows h κ l m n u w)))
    (hb : ∀ z, ‖bandProfile χ (inputRows h κ l m n u w) z‖ ≤ D) :
    ∀ᵐ E ∂bandMeasure a b,
      N F E = (χ E:ℂ) • fieldData u w v (Real.sqrt E/h) := by
  have hu : Integrable (fun x ↦ F x) := by
    apply cutoff_l1 hs
    filter_upwards [hv,hf] with x hx hy
    intro hx'
    simp [hy,hx hx']
  filter_upwards [measured_values hN hu hc hb] with E he
  rw [he,cancel_pair hm hn hf hl]

#print axioms angular_scalars
#print axioms plane_mask_row
#print axioms cancel_pair
#print axioms input_identity

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
