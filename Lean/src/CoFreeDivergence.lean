import CoWKBSupport

/-! Lemma 5.2, lines 1531–1533. The only integration rule used in
this step is the ordinary compactly supported divergence formula. It
has no phase, frequency, or nonstationary estimate in its hypotheses. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal ComplexConjugate
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial

def divergence (V : Velocity) (x : Plane) :=
  ∑ i : Fin 2, inner ℝ (fderiv ℝ V x (basisVec i)) (basisVec i)

def DivergenceRule : Prop :=
  ∀ (S : Set Plane), IsOpen S → ∀ (V : Velocity), ContDiffOn ℝ 1 V S →
    ∀ (g f : Amplitude), ContDiffOn ℝ 1 g S → ContDiff ℝ 1 f →
    HasCompactSupport f → tsupport f ⊆ S →
    (∫ z in S, alongY V g z * f z) =
      -(∫ z in S, g z * (alongY V f z + (divergence V z:ℂ)*f z))

def oscillation (k : ℝ) (ψ : ScalarField) (z : Plane) : ℂ :=
  Complex.exp (Complex.I * (k:ℂ) * (ψ z:ℂ))

def normalizedField (Y : Velocity) (r : ScalarField) : Velocity := fun z ↦ r z • Y z

def phaseIntegral (S : Set Plane) (k : ℝ) (ψ : ScalarField) (f : Amplitude) :=
  ∫ z in S, oscillation k ψ z * f z

theorem oscillation_unit (k : ℝ) (ψ : ScalarField) (z : Plane) :
    ‖oscillation k ψ z‖ = 1 := by
  simp [oscillation,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem along_normalized (Y : Velocity) (r : ScalarField) (f : Amplitude) (x : Plane) :
    alongY (normalizedField Y r) f x = (r x:ℂ)*alongY Y f x := by
  rw [alongY,normalizedField,map_smul,Complex.real_smul,alongY]

theorem oscillation_derivative (Y : Velocity) (r ψ : ScalarField) (k : ℝ) (x : Plane)
    (hp : DifferentiableAt ℝ ψ x) (hr : r x * transport Y ψ x = 1) :
    alongY (normalizedField Y r) (oscillation k ψ) x =
      Complex.I*(k:ℂ)*oscillation k ψ x := by
  have ha := Complex.ofRealCLM.hasFDerivAt.comp x hp.hasFDerivAt
  have hb := (ha.const_mul (Complex.I*(k:ℂ))).cexp
  change fderiv ℝ (fun z ↦ Complex.exp
    (Complex.I * (k:ℂ) * (Complex.ofRealCLM ∘ ψ) z)) x (r x • Y x) = _
  rw [hb.fderiv]
  have he : ((r x:ℂ)*(fderiv ℝ ψ x (Y x):ℂ)) = 1 := by
    rw [← Complex.ofReal_mul]
    simpa [transport] using congrArg Complex.ofReal hr
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    Function.comp_apply,Complex.ofRealCLM_apply,map_smul,Complex.real_smul,
    smul_eq_mul,oscillation]
  linear_combination Complex.I * (k:ℂ) *
    Complex.exp (Complex.I*(k:ℂ)*(ψ x:ℂ)) * he

theorem integrate_once (hB : DivergenceRule)
    {S : Set Plane} (ho : IsOpen S) {Y : Velocity} {r ψ : ScalarField}
    {f : Amplitude} {k : ℝ} (hV : ContDiffOn ℝ 1 (normalizedField Y r) S)
    (hp : ContDiffOn ℝ 1 ψ S) (hr : ∀ z ∈ S, r z * transport Y ψ z = 1)
    (hc : ContDiff ℝ 1 f) (hf : HasCompactSupport f) (hs : tsupport f ⊆ S) :
    Complex.I*(k:ℂ)*phaseIntegral S k ψ f =
      -phaseIntegral S k ψ (ibp Y (asComplex r)
        (asComplex (divergence (normalizedField Y r))) f) := by
  have hφ : ContDiffOn ℝ 1 (oscillation k ψ) S := by
    have hψ : ContDiffOn ℝ 1 (fun z ↦ (ψ z : ℂ)) S :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hp
    exact ((contDiffOn_const (c := Complex.I * (k:ℂ))).mul hψ).cexp
  have he := hB S ho _ hV _ _ hφ hc hf hs
  have hl : (∫ z in S, alongY (normalizedField Y r) (oscillation k ψ) z*f z) =
      Complex.I*(k:ℂ)*phaseIntegral S k ψ f := by
    rw [phaseIntegral,← integral_const_mul]
    apply setIntegral_congr_fun ho.measurableSet
    intro z hz
    dsimp only
    rw [oscillation_derivative Y r ψ k z
      ((hp.contDiffAt (ho.mem_nhds hz)).differentiableAt one_ne_zero) (hr z hz),mul_assoc]
  rw [← hl,he]
  simp only [phaseIntegral,along_normalized,ibp,Pi.add_apply,Pi.mul_apply,asComplex]

#print axioms oscillation_unit
#print axioms along_normalized
#print axioms oscillation_derivative
#print axioms integrate_once
end Helmholtz.Paper.WKB
end
