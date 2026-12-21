import Helmholtz.P1S4ScreenRow
import Helmholtz.P1S4HalfRead
import Helmholtz.P1S4LegMask

/-! Lemma 4.4, C. Uniform row bounds for the Fourier
projection at every observation point. The spatial modulus
is quantified on balls of radius h r², independent of x. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Mode Helmholtz.P1S4Rows Helmholtz.P1S4Actual
open Helmholtz.P1S4Resolvent
open scoped Real ComplexConjugate
namespace Helmholtz.P1S4Local

variable {b : Symbol} {h : ℝ}

theorem screen_read (hb : Pure b) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ h > 0, ∀ x,
    ∃ u, Read (projection b h x) u (A/h) ∧ Modulus u h B ∧ u x = fixedRow b h x := by
  obtain ⟨A,hA,h₁⟩ := hb.row_norm
  obtain ⟨_,R,ht⟩ := budget hb.smooth hb.compact
  have hR := ht.radius
  refine ⟨A,2*π*R*A,hA,by positivity,?_⟩
  intro h hh x
  obtain ⟨u,hc,ha,he,hu⟩ := section_row hb hh x
  have hs (z : Plane) : ‖u z‖ ≤ A/h := by
    rw [← Lp.norm_fourier_eq]
    refine le_trans ?_ (h₁ h hh x)
    rw [← hu,← Lp.norm_fourier_eq (u x)]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [he z,he x] with ξ hξ hx
    simp only [hξ,hx,norm_mul,RCLike.norm_conj,mode_norm,le_refl]
  refine ⟨u,⟨hc,hs,ha⟩,?_,hu⟩
  intro r hr hR' z w hz
  let D := 2*π*R*r
  have hp : 0 ≤ D := by unfold D; positivity
  have h₂ : ‖𝓕 (u z-u w)‖ ≤ ‖(D:ℂ) • (𝓕 (u x) : State)‖ := by
    rw [sub_eq_add_neg,FourierTransform.fourier_add,FourierTransform.fourier_neg,← sub_eq_add_neg]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [he z,he w,he x,Lp.coeFn_sub (𝓕 (u z) : State) (𝓕 (u w)),
      Lp.coeFn_smul (D:ℂ) (𝓕 (u x) : State)] with ξ hξ hw hx h₃ h₄
    rw [h₃,h₄,Pi.sub_apply,Pi.smul_apply,hξ,hw,hx,← sub_mul,← map_sub,
      norm_smul,Complex.norm_real,Real.norm_of_nonneg hp,norm_mul,norm_mul,
      RCLike.norm_conj,RCLike.norm_conj,mode_norm,one_mul]
    by_cases hz' : screen b h x ξ = 0
    · simp [hz']
    have h₅ := ht.support (x,(2*π*h) • ξ) (by exact Complex.ofReal_ne_zero.mpr hz')
    change ‖(2*π*h) • ξ‖ ≤ _ at h₅
    rw [norm_smul,Real.norm_of_nonneg (by positivity)] at h₅
    refine mul_le_mul_of_nonneg_right ((mode_lip _ _ _).trans ?_) (norm_nonneg _)
    have h₆ : dist z w ≤ h*r := hz.trans (mul_le_mul_of_nonneg_left (sq_le hr hR') hh.le)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₆ (by positivity))
      (norm_nonneg _)).trans ?_
    unfold D
    exact (show 2*π*(h*r)*‖ξ‖ = (2*π*h*‖ξ‖)*r by ring).trans_le
      (mul_le_mul_of_nonneg_right h₅ hr)
  rw [Lp.norm_fourier_eq,norm_smul,Complex.norm_real,Real.norm_of_nonneg hp,
    Lp.norm_fourier_eq] at h₂
  exact h₂.trans ((mul_le_mul_of_nonneg_left (hs x) hp).trans_eq (by unfold D; ring))

#print axioms screen_read
end Helmholtz.P1S4Local
end
