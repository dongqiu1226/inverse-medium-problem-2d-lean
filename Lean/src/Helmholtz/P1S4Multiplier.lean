import Helmholtz.Interfaces

/-! Lemma 4.2, lines 895–898, C. Real bounded multiplication
on physical or Fourier L², with the pointwise action and the
adjoint checked explicitly. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces
open scoped InnerProduct ComplexConjugate
namespace Helmholtz.P1S4Resolvent

def Multiplier (a : Plane → ℝ) (T : Op) : Prop :=
  ∀ f : State, ∀ᵐ x ∂volume, T f x = (a x:ℂ) * f x

variable {a : Plane → ℝ} {C : ℝ} {T : Op}

theorem multiplier (ha : Measurable a) (hc : 0 ≤ C) (hb : ∀ x, |a x| ≤ C) :
    ∃ T : Op, Multiplier a T ∧ ‖T‖ ≤ C := by
  let F (f : State) (x : Plane) : ℂ := (a x:ℂ) * f x
  have hm (f : State) : MemLp (F f) 2 volume := by
    refine ((Lp.memLp f).const_mul (C:ℂ)).mono
      ((ha.complex_ofReal.aestronglyMeasurable).mul (Lp.memLp f).aestronglyMeasurable) ?_
    filter_upwards with x
    simp only [F]
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg hc,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  let G : State → State := fun f => (hm f).toLp (F f)
  have he (f : State) : ⇑(G f) =ᵐ[volume] F f := (hm f).coeFn_toLp
  let L : State →ₗ[ℂ] State :=
    { toFun := G
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [he (f+g),he f,he g,Lp.coeFn_add (G f) (G g),Lp.coeFn_add f g]
          with x h₁ h₂ h₃ h₄ h₅
        simp only [h₁,h₄,Pi.add_apply,h₂,h₃,F,h₅,mul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [he (c • f),he f,Lp.coeFn_smul c (G f),Lp.coeFn_smul c f]
          with x h₁ h₂ h₃ h₄
        change G (c • f) x = (c • G f) x
        simp only [h₁,h₃,Pi.smul_apply,h₂,F,h₄,smul_eq_mul,mul_left_comm] }
  have hL (f : State) : ‖L f‖ ≤ C*‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [he f] with x hx
    change ‖G f x‖ ≤ _
    rw [hx]
    simp only [F]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  exact ⟨L.mkContinuous C hL,he,opNorm_le_bound _ hc hL⟩

theorem Multiplier.inner (h : Multiplier a T) (f g : State) :
    inner ℂ (T f) g = inner ℂ f (T g) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h f,h g] with x hx hy
  rw [hx,hy,RCLike.inner_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

theorem Multiplier.selfAdjoint (h : Multiplier a T) : T† = T := by
  ext f : 1
  apply ext_inner_right ℂ
  intro g
  rw [adjoint_inner_left,h.inner]

#print axioms multiplier
#print axioms Multiplier.inner
#print axioms Multiplier.selfAdjoint
end Helmholtz.P1S4Resolvent
end
