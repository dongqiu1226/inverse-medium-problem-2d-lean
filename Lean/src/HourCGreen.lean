import HourCGraph

/-!
The bilinear detector is annihilated on the image of P on compact
tests. This uses the conjugate test in the weak equation. No assertion
of self-adjointness of the outgoing resolvent enters the calculation.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProduct ComplexConjugate Real Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

theorem star_test (f : CompactTest) : star (insertTest f) = insertTest (conjugated f) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (insertTest f),embed_ae area (f.val.comp coordinates),
    embed_ae area ((conjugated f).val.comp coordinates)] with z hs h h'
  rw [hs]
  change star (embed area (f.val.comp coordinates) z) =
    embed area ((conjugated f).val.comp coordinates) z
  rw [h,h']
  rfl

theorem star_free (t : ℝ) (f : CompactTest) :
    star (freeDifferential t f) = freeDifferential t (conjugated f) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (freeDifferential t f),embed_ae area (kineticDisk t f),
    embed_ae area (kineticDisk t (conjugated f))] with z hs h h'
  rw [hs]
  change star (embed area (kineticDisk t f) z) = embed area (kineticDisk t (conjugated f)) z
  rw [h,h']
  exact (kinetic_conj t f (coordinates z)).symm

variable (M : Model ℂ)

theorem star_base (v : X) : star (baseOp area coordinates M v) =
    baseOp area coordinates M (star v) := by
  unfold baseOp
  apply Lp.ext
  let q := baseValue coordinates M
  filter_upwards [Lp.coeFn_star (pointwise area q v),Lp.coeFn_star v,
    pointwise_ae area q v,pointwise_ae area q (star v)] with z h₁ h₂ h₃ h₄
  change star (pointwise area q v) z = pointwise area q (star v) z
  rw [h₁,Pi.star_apply,h₃,h₄,h₂,Pi.star_apply]
  change conj (q z * v z) = q z * conj (v z)
  rw [map_mul,show conj (q z) = q z from Complex.conj_ofReal _]

theorem star_diff (t : ℝ) (f : CompactTest) :
    star (differential insertTest (freeDifferential t) (baseOp area coordinates M) f) =
      differential insertTest (freeDifferential t) (baseOp area coordinates M) (conjugated f) := by
  have hs (u v : X) : star (u-v) = star u - star v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (u-v),Lp.coeFn_sub u v,Lp.coeFn_sub (star u) (star v),
      Lp.coeFn_star u,Lp.coeFn_star v] with z ha hb hc hd he
    rw [ha,Pi.star_apply,hb,hc,Pi.sub_apply,Pi.sub_apply,hd,he,Pi.star_apply,Pi.star_apply,star_sub]
  rw [differential,differential,hs,star_free,star_base,star_test]

theorem green_bilinear (t : ℝ) (f : CompactTest) (v : X)
    (hv : Weak insertTest (freeDifferential t) (baseOp area coordinates M) v 0) :
    bilinear v (differential insertTest (freeDifferential t) (baseOp area coordinates M) f) = 0 := by
  rw [pair_symm,pair_inner,star_diff,hv (conjugated f),inner_zero_right]

theorem detector_zero {k : ℝ} {F : DiskOp} {B : ℂ → ℂ}
    (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (hk : 1 ≤ k) (hg : GPSDirect k⁻¹ F) (hj : Normalized B) (hu : Fundamental B)
    (hf : Represents area F (radial coordinates k⁻¹ B)) (f : CompactTest) (x : Angle) :
    probeAt M k F x (action M k⁻¹ (insertTest f)) = 0 := by
  have ht := inv_pos.mpr (zero_lt_one.trans_le hk)
  have hw := total_weak M bg hb ht (inv_le_one_of_one_le₀ hk) hg hj hu hf (x+az π)
  rw [probe_apply,compact_action M ht hu hf,green_bilinear M _ f _ hw,mul_zero]

#print axioms star_diff
#print axioms detector_zero
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
