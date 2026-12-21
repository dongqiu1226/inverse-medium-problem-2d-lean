import ScWindowKernel

/-!
Lemma 4.2, lines 799–800. Uncut propagator for a fixed real
compact energy profile. The constants are chosen before the
coefficient, the scale, both spatial points, and all real times.
Only ordinary, fixed-scale assumptions occur as API inputs.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph


def identityOp : Op := ContinuousLinearMap.id ℂ Signal

theorem identity_bound (m : ℕ) (h : ℝ) : SobolevBound identityOp m h 1 := by
  intro u r hu
  rw [one_mul]
  exact hu

theorem identity_adjoint : ContinuousLinearMap.adjoint identityOp = identityOp := by
  ext u : 1
  apply inner_separates
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem identity_propagated (U : ℝ → Op) (H : Op) :
    propagated identityOp identityOp U H = fun t ↦ (U t).comp H := by
  funext t
  ext u : 1
  rw [propagated,tested,identity_adjoint]
  rfl

variable {a D F Λ : ℝ} {χ : ℝ → ℝ}

theorem physical_kernel (spec : PositiveSpectralTheorem) (inv : InverseL1 physicalFrame)
    (rule : UnitScaleProduct) (dil : FourierDilation)
    (ha : 0 < a) (hd : 0 < D) (L : Plane → List Plane → ℝ)
    (hΛ : 0 ≤ Λ) (hF : 0 ≤ F)
    (hχ : Measurable χ) (hχ' : ∀ r, |χ r| ≤ F) (hsupp : ∀ r, Λ < |r| → χ r = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ n : ScalarField, ContDiff ℝ ∞ n → (∀ x, n x ∈ Icc a D) →
      (∀ v vs x, |along (step n v) vs x| ≤
        L v vs * h ^ (-(39/40:ℝ)*(vs.length:ℝ))) →
      ∀ p : Weights n,
      ∃ (Ω : Type) (meas : MeasurableSpace Ω),
      letI := meas
      ∃ (μ : Measure Ω) (Φ : Coordinates μ) (E : Ω → ℝ)
        (U : ℝ → Op) (H : Op) (W : (ℝ → Plane → Plane → ℂ)),
        SFinite μ ∧ Function.Surjective Φ ∧ Measurable E ∧ (∀ ξ, 0 ≤ E ξ) ∧
        (∀ x y, operator p h x y ↔ spectralGraph Φ E x y) ∧
        (∀ t, Mult Φ (phase E (1*t) h) (U t)) ∧
        Mult Φ (fun ξ ↦ (χ (E ξ):ℂ)) H ∧
        joint W ∧ KernelOf W (fun t ↦ (U t).comp H) ∧
        (∀ t x y, ‖W t x y‖ ≤ C * (h⁻¹)^2) ∧
        ∀ t M Z : ℝ, 0 ≤ Z → ‖(U t).comp H‖ ≤ Z*h^(3*(M+2)) →
          ∀ x y, ‖W t x y‖ ≤ (2*C+Z*sourceCost 1^2)*h^M := by
  obtain ⟨J,hJ,hroot⟩ := uniform_root_multipliers rule dil ha hd L (2*(0+1))
  let K := ellipticCost J Λ (2*(0+1))
  let C := (1*K)^2 * F * sourceCost 1^2 + 1
  have hK : 0 ≤ K := by unfold K ellipticCost; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro h hh hu n hn hn' hk p
  have hpos (x : Plane) : 0 < n x := ha.trans_le (hn' x).1
  obtain ⟨Ω,meas,hq⟩ := realise spec p hpos h
  letI := meas
  obtain ⟨μ,Φ,E,sf,onto,hE,h₀,rep⟩ := hq
  obtain ⟨P,Q,hP,hp,hQ,hclip⟩ := spectral_cutoffs onto hE Λ hΛ
  obtain ⟨U,ev⟩ := spectral_flow onto hE 1 h
  have hm : Measurable (fun ξ ↦ (χ (E ξ):ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hχ.comp hE)
  obtain ⟨H,hH,hb⟩ := spectral_multiplier Φ onto hm hF (fun ξ ↦ by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hχ' _)
  have hr := hroot h hh hu n hn hn' hk p
  have he : EnergyRegular Φ E Λ h 0 K := actual_regularity p hpos rep hclip hQ
    (zero_le_one.trans hJ) (fun i hi ↦ (hr _ hi).1) (fun i hi ↦ (hr _ hi).2)
  have hs (ξ : Ω) (hg : Λ < |E ξ|) : (χ (E ξ):ℂ) = 0 := by
    rw [hsupp _ hg,Complex.ofReal_zero]
  obtain ⟨W,hc,hw,hbasic,hlift⟩ := window_kernel inv hh ev hclip hΛ hb hs hH hp hP
    hK zero_le_one he (identity_bound 0 h) (identity_bound 0 h)
  rw [identity_propagated] at hw hlift
  refine ⟨Ω,meas,μ,Φ,E,U,H,W,sf,onto,hE,h₀,rep,ev,hb,hc,hw,?_,?_⟩
  · exact fun t x y ↦ (hbasic t x y).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))
  · intro t M Z hz hl x y
    refine (hlift t M Z hz hl x y).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    unfold C
    linarith

#print axioms identity_bound
#print axioms identity_adjoint
#print axioms identity_propagated
#print axioms physical_kernel

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
