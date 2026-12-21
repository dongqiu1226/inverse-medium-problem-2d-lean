import Helmholtz.P1S4Phase

/-! Lemma 4.4, C. Integration by parts in the physical momentum
variables. Each derivative has support in the original closed
support, so the same lower bound on the phase gradient is retained. -/
noncomputable section
open Set MeasureTheory Helmholtz.Data
open scoped ContDiff
namespace Helmholtz.P1S4Phase

abbrev Coeff := Fin 2 → Plane → ℂ

def step (c : Coeff) (F : Plane → ℂ) (ξ : Plane) : ℂ :=
  -∑ i : Fin 2, fderiv ℝ (F * c i) ξ (basis i)

theorem step_support (c : Coeff) (F : Plane → ℂ) : tsupport (step c F) ⊆ tsupport F := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro ξ hξ
  by_contra h
  have hz (i : Fin 2) : fderiv ℝ (F * c i) ξ = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun he => h (tsupport_mul_subset_left he))
  exact hξ (by simp [step,hz])

private theorem compact_mul {u : Plane → ℂ} (hk : HasCompactSupport u)
    (hu : ContDiff ℝ ∞ u) {v : Plane → ℂ} (hv : ContDiff ℝ ∞ v) (e : Plane) :
    Integrable (fun ξ => fderiv ℝ u ξ e * v ξ) ∧
    Integrable (fun ξ => u ξ * fderiv ℝ v ξ e) ∧
    Integrable (fun ξ => u ξ * v ξ) := by
  have hd {g : Plane → ℂ} (hg : ContDiff ℝ ∞ g) :
      Continuous (fun ξ => fderiv ℝ g ξ e) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  exact ⟨((hd hu).mul hv.continuous).integrable_of_hasCompactSupport
      (hk.fderiv_apply ℝ e).mul_right,
    (hu.continuous.mul (hd hv)).integrable_of_hasCompactSupport hk.mul_right,
    (hu.continuous.mul hv.continuous).integrable_of_hasCompactSupport hk.mul_right⟩

theorem parts {c : Coeff} {F E : Plane → ℂ} {L : ℝ}
    (hk : HasCompactSupport F) (hf : ContDiff ℝ ∞ F) (he : ContDiff ℝ ∞ E)
    (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hid : ∀ ξ ∈ tsupport F, (∑ i : Fin 2, c i ξ * fderiv ℝ E ξ (basis i)) = ↑L * E ξ) :
    (L:ℂ) * (∫ ξ, F ξ * E ξ) = ∫ ξ, step c F ξ * E ξ := by
  let G := fun i => F * c i
  have hg (i) : ContDiff ℝ ∞ (G i) := hf.mul (hc i)
  have hgk (i) : HasCompactSupport (G i) := hk.mul_right
  have hint (i) := compact_mul (hgk i) (hg i) he (basis i)
  have hibp (i) :
      (∫ ξ, G i ξ * fderiv ℝ E ξ (basis i)) = -∫ ξ, fderiv ℝ (G i) ξ (basis i) * E ξ :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hint i).1 (hint i).2.1 (hint i).2.2
      (fun ξ _ => (hg i).differentiable (by simp) ξ) (fun ξ _ => he.differentiable (by simp) ξ)
  have point (ξ : Plane) :
      (L:ℂ) * (F ξ * E ξ) = ∑ i : Fin 2, G i ξ * fderiv ℝ E ξ (basis i) := by
    by_cases h : F ξ = 0
    · simp [G,h]
    · rw [mul_left_comm,← hid ξ (subset_tsupport _ h),Finset.mul_sum]
      simp only [G,Pi.mul_apply,mul_assoc]
  rw [← integral_const_mul]
  simp_rw [point]
  rw [integral_finsetSum _ (fun i _ => (hint i).2.1)]
  simp_rw [hibp,step,neg_mul,Finset.sum_mul,integral_neg]
  rw [integral_finsetSum _ (fun i _ => (hint i).1),Finset.sum_neg_distrib]

#print axioms step_support
#print axioms parts
end Helmholtz.P1S4Phase
end
