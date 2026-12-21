import Helmholtz.P1S4Ball

/-! Lemma 4.2, C. Representatives of phase-space cutoffs have
a common row norm and a common row Lipschitz bound, with explicit
dimension-dependent powers of h. -/
noncomputable section
open Set Metric MeasureTheory FourierTransform Helmholtz.Data Helmholtz.Interfaces
open Helmholtz.P1S4Mean
open scoped Real
namespace Helmholtz.P1S4Rows

variable {b : Pair → ℂ} {h C R : ℝ}

theorem Budget.compare (hb : Budget b C R) (hh : 0 < h) (hone : h ≤ 1) (f : State)
    (x y : Plane) :
    ‖series b h f x - series b h f y‖ ≤
      ((2*π*R+1)*C*R*Real.sqrt unitArea/h^2)*dist x y*‖f‖ := by
  have hp := hb.pos
  have hq := hb.radius
  let g := fun ξ => value b h x ξ * (𝓕 f : State) ξ - value b h y ξ * (𝓕 f : State) ξ
  have he (ξ) (hξ : ξ ∉ closedBall 0 (R/h)) : g ξ = 0 := by
    simp only [g,hb.vanish hh x ξ hξ,hb.vanish hh y ξ hξ,zero_mul,sub_self]
  rw [series,series,← integral_sub (hb.integrable hh f x) (hb.integrable hh f y)]
  change ‖∫ ξ, g ξ‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  refine (norm_integral_le_integral_norm _).trans ?_
  let D := ((2*π*R+1)*C/h) * dist x y
  have hd : 0 ≤ D := by unfold D; positivity
  have hi := ((Lp.memLp (𝓕 f : State)).norm.locallyIntegrable (by norm_num))
    |>.integrableOn_isCompact (isCompact_closedBall 0 (R/h))
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (hi.const_mul D) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
    unfold g
    rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (hb.lip hh hone x y ξ hξ) (norm_nonneg _)
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (cut_mass f (div_pos hq hh)) hd).trans_eq (by unfold D; ring)

def Rows (B : Op) (U L : ℝ) : Prop :=
  ∀ f : State, ∃ F : Plane → ℂ, ⇑(B f) =ᵐ[volume] F ∧
    (∀ x, ‖F x‖ ≤ U*‖f‖) ∧
    ∀ x y, ‖F x-F y‖ ≤ L*dist x y*‖f‖

theorem Budget.rows (hb : Budget b C R) (hh : 0 < h) (hone : h ≤ 1) {B : Op}
    (hB : ∀ f : State, ⇑(B f) =ᵐ[volume] series b h f) :
    Rows B (C*R*Real.sqrt unitArea/h) ((2*π*R+1)*C*R*Real.sqrt unitArea/h^2) :=
  fun f => ⟨series b h f,hB f,hb.uniform hh f,hb.compare hh hone f⟩

#print axioms Budget.compare
#print axioms Budget.rows
end Helmholtz.P1S4Rows
end
