import ScLowGram

/-!
Paper 4.7, lines 1158–1163. Identify both angular
orientations including E, h² and χ². The field correction
in the source convention has positive sign.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


def inOrder (rev : Bool) (A B : CircleL2) : TwoAngles :=
  if rev then angularPair B A else angularPair A B

def orderRows (rev : Bool) (R U : ResolvingRows) : FieldPair :=
  if rev then (U,R) else (R,U)

theorem inner_order (rev : Bool) (A B r t : CircleL2) :
    inner ℂ (inOrder rev A B) (inOrder rev r t) = gram A r * gram B t := by
  cases rev <;> simp [inOrder,angular_pair_inner,mul_comm]

theorem order_integrable {C : ℝ} {r t : RowFamily}
    (hr : boundedRow r) (ht : rowControl t C)
    (rev : Bool) (v : Signal) :
    Integrable (fun x : Plane ↦ v x • inOrder rev (r x) (t x)) := by
  have h := (contraction_integrable hr (weight_acceptable ht v) rev).smul
    (((2*Real.pi:ℝ):ℂ)⁻¹)
  refine h.congr ?_
  filter_upwards with x
  simp only [Pi.smul_apply,multiplyRow,ordered_smul]
  rw [smul_comm]
  cases rev <;> rfl

theorem inner_order_integral {C : ℝ} {r t : RowFamily}
    (hr : boundedRow r) (ht : rowControl t C)
    (rev : Bool) (v : Signal) (A B : CircleL2) (χ : ℝ) :
    inner ℂ ((χ:ℂ) • inOrder rev A B) ((χ:ℂ) • orderedInteraction rev r t v) =
      ∫ x : Plane, (χ:ℂ)^2*v x * (gram A (r x)*gram B (t x)) := by
  let g := inOrder rev A B
  have he := ((innerSL ℂ g).restrictScalars ℝ).integral_comp_comm
    (order_integrable hr ht rev v)
  symm at he
  change inner ℂ g (∫ x : Plane, v x • inOrder rev (r x) (t x)) =
    ∫ x : Plane, inner ℂ g (v x • inOrder rev (r x) (t x)) at he
  have hi : orderedInteraction rev r t v =
      ∫ x : Plane, v x • inOrder rev (r x) (t x) := by cases rev <;> rfl
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,hi,he,
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold g
  rw [inner_smul_right,inner_order]
  ring

variable {h E L D C : ℝ} {K : SpatialKernel} {m n q : Medium}
variable {s t : RowFamily} {v : Signal}

theorem angular_low_identity (hh : 0 < h)
    (hm : ∀ x, 0 < m x) (hn : ∀ x, 0 < n x)
    (hs : rowControl (diskRow L s) C) (ht : rowControl (diskRow L t) C)
    (hk : Continuous (Function.uncurry (lowKernel E m q K)))
    (hb : ∀ x y, ‖lowKernel E m q K x y‖ ≤ D)
    (hq : ∀ x, L < ‖x‖ → q x = 0) (hv : onDisk L v)
    (rev : Bool) (A B : CircleL2) (χ : ℝ) :
    (gramScale h:ℂ)⁻¹ *
      inner ℂ ((χ:ℂ) • inOrder rev A B)
        ((χ:ℂ) • orderedInteraction rev (lowRow L E m q K s) (diskRow L t) v) =
      lowProduct h E χ m n q K A B s t v := by
  have hr : boundedRow (lowRow L E m q K s) :=
    transport_disk hk hb (disk_row_l1 hs) L
  rw [inner_order_integral hr ht,lowProduct,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  by_cases h : ‖x‖ ≤ L
  · exact low_point hh hm hn hs t hk hb hq A B χ h (v x)
  simp [hx (lt_of_not_ge h)]

#print axioms inner_order
#print axioms order_integrable
#print axioms inner_order_integral
#print axioms angular_low_identity

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
