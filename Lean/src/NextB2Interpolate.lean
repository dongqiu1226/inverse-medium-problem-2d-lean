import NextB2Slice

/-! Real interpolation by integration of the estimates in NextB2Slice.
The common scalar ∫(1+t²)⁻¹ dt cancels. The endpoint estimates
supply integrability before every exchange of integrations. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel Helmholtz.P1S5Polar
open MeasureTheory Filter
set_option maxHeartbeats 2100000

variable {A : P1S5Kernel.Matrix} {C R B : ℝ} {k : ℕ} {v : Contrast}

def rational (t : ℝ) := (1+t^2)⁻¹
def total := ∫ t, rational t
def gram (k : ℕ) (v : Contrast) (ξ : Plane) := (graph k v ξ)^2/weight ξ
def joint (k : ℕ) (v : Contrast) (p : Plane × ℝ) := slice k v p.2 p.1 ^ 2

theorem rational_int : Integrable rational := integrable_inv_one_add_sq
theorem total_pos : 0 < total := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => by unfold rational;positivity)
    rational_int).mpr
  have h : Function.support rational = Set.univ :=
    Set.eq_univ_of_forall fun t => (show 0 < rational t by unfold rational;positivity).ne'
  rw [h]
  exact Measure.measure_pos_of_mem_nhds _ (x:=(0:ℝ)) Filter.univ_mem

theorem gram_meas (k : ℕ) (v : Contrast) : Measurable (gram k v) :=
  ((graph_meas k v).pow_const 2).div weight_continuous.measurable

theorem gram_pos (k : ℕ) (v : Contrast) (ξ : Plane) : 0 ≤ gram k v ξ :=
  div_nonneg (sq_nonneg _) (weightE_pos _).le

theorem gram_int (h : Square (graph k v) B) : Integrable (gram k v) :=
  h.int.mono_nonneg (gram_meas _ _).aestronglyMeasurable
    (Eventually.of_forall (gram_pos _ _))
    (Eventually.of_forall fun ξ => div_le_self (sq_nonneg _) (weight_one ξ))

theorem joint_scale (k : ℕ) (v : Contrast) (ξ : Plane) (t : ℝ) :
    joint k v (ξ,t) = ((graph k v ξ)^2/(weight ξ)^2)*rational (t*(weight ξ)⁻¹) := by
  have hw := weightE_pos ξ
  rw [joint,slice,div_pow,denom_sq,rational,← div_eq_mul_inv t,div_pow,
    ← div_eq_mul_inv]
  field_simp <;> ring

theorem joint_line (k : ℕ) (v : Contrast) (ξ : Plane) :
    Integrable (fun t => joint k v (ξ,t)) ∧
    (∫ t, joint k v (ξ,t)) = total*gram k v ξ := by
  have hw := weightE_pos ξ
  simp_rw [joint_scale]
  refine ⟨(rational_int.comp_mul_right' (inv_ne_zero hw.ne')).const_mul _,?_⟩
  rw [integral_const_mul,Measure.integral_comp_mul_right,smul_eq_mul,gram,total]
  simp only [abs_inv,abs_of_pos hw,inv_inv]
  field_simp <;> ring

theorem joint_int (h : Square (graph k v) B) :
    Integrable (joint k v) (volume.prod volume) := by
  apply (integrable_prod_iff ((slice_joint k v).pow_const 2).aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun ξ => (joint_line k v ξ).1,?_⟩
  refine ((gram_int h).const_mul total).congr (Eventually.of_forall ?_)
  intro ξ
  change total*gram k v ξ = ∫ t, ‖joint k v (ξ,t)‖
  rw [← (joint_line k v ξ).2]
  apply integral_congr_ae
  filter_upwards with t
  exact (Real.norm_of_nonneg (sq_nonneg _)).symm

theorem joint_eq (h : Square (graph k v) B) :
    (∫ t, ∫ ξ, slice k v t ξ^2) = total*(∫ ξ, gram k v ξ) := by
  rw [← integral_const_mul]
  refine (integral_integral_swap (f := fun ξ t => slice k v t ξ ^ 2) (joint_int h)).symm.trans ?_
  exact integral_congr_ae (Eventually.of_forall fun ξ => (joint_line _ _ ξ).2)

theorem gram_zero (v : Contrast) : (∫ ξ, gram 0 v ξ) = negativeHalf v^2 := by
  rw [← half_norm,energy]
  apply integral_congr_ae
  filter_upwards [half_ae v] with ξ hx
  rw [gram,graph,pow_zero,one_mul,hx,divide,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    inv_pow,Real.sq_sqrt (weightE_pos ξ).le,div_eq_mul_inv,mul_comm]

theorem schur_three_halves (ha : Regular C R A) (he : Estimates C (Function.uncurry A))
    (hv : Integrable (⇑v) volume) :
    Integrable (gram 2 (ha.bound.act v)) ∧
      (∫ ξ, gram 2 (ha.bound.act v) ξ) ≤ (23*M (cover C R)*negativeHalf v)^2 := by
  have h₁ := strong_two ha he hv
  have h₀ := graph_zero v
  refine ⟨gram_int h₁,?_⟩
  have hl : ∀ᵐ t ∂(volume : Measure ℝ), (∫ ξ, slice 2 (ha.bound.act v) t ξ^2) ≤
      (23*M (cover C R))^2*(∫ ξ, slice 0 v t ξ^2) := by
    have hz : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by rw [ae_iff];simp
    exact hz.mono fun _ ht => slice_bound ha he hv ht
  have hm := integral_mono_ae (joint_int h₁).integral_prod_right
    ((joint_int h₀).integral_prod_right.const_mul ((23*M (cover C R))^2)) hl
  change (∫ t, ∫ ξ, slice 2 (ha.bound.act v) t ξ^2) ≤
    ∫ t, (23*M (cover C R))^2*(∫ ξ, slice 0 v t ξ^2) at hm
  rw [joint_eq h₁,integral_const_mul,joint_eq h₀,gram_zero] at hm
  exact le_of_mul_le_mul_left (hm.trans_eq (by ring)) total_pos

end Helmholtz.Simple.Upper.HalfOrder
end
