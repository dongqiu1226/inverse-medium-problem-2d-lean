import Helmholtz.P1S6Disk
import Helmholtz.P1S6OutgoingBasic

/-! Lemma 6.2, lines 2310–2332. Class C. The bilinear physical readout has no complex conjugation. A rapidly decreasing last source absorbs any fixed power loss, including the actual k² prefactor. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow Filter
open scoped Real
namespace Cone


variable {t : ℕ → ℝ} {u v : ℕ → Waves area}

def bilinear (u v : Waves area) := ∫ z, u z * v z ∂area

theorem bilinear_bound (u v : Waves area) : ‖bilinear u v‖ ≤ ‖u‖ * ‖v‖ := by
  have he : bilinear u v = inner ℂ (star u) v := by
    rw [bilinear,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_star u] with z hz
    rw [hz,RCLike.inner_apply]
    simp [mul_comm]
  have hs : ‖star u‖ ≤ ‖u‖ := by
    rw [← one_mul ‖u‖]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_star u] with z hz
    rw [hz]
    simp
  rw [he]
  exact (norm_inner_le_norm (𝕜:=ℂ) _ _).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))

theorem bilinear_small (ht : ∀ i, 0 < t i) (hu : Moderate t u) (hv : Negligible t v)
    (d : ℕ) (c : ℂ) :
    Negligible t (fun i => (t i^d)⁻¹ • (c * bilinear (u i) (v i))) := by
  obtain ⟨l,C,hC,h⟩ := hu
  intro j
  obtain ⟨D,hD⟩ := hv (j+d+l)
  refine ⟨‖c‖*C*D,?_⟩
  filter_upwards [h,hD] with i hi hj
  have hp := ht i
  change ‖(t i^d)⁻¹ • (c * bilinear (u i) (v i))‖ ≤ _
  rw [norm_smul,norm_mul,Real.norm_of_nonneg (by positivity)]
  have hh := (bilinear_bound (u i) (v i)).trans
    (mul_le_mul hi hj (norm_nonneg _) ((norm_nonneg _).trans hi))
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh (norm_nonneg c)) (by positivity)).trans_eq ?_
  rw [pow_add,pow_add]
  field_simp


#print axioms bilinear
#print axioms bilinear_bound
#print axioms bilinear_small
end Cone
end Helmholtz.Instability.P1HS

