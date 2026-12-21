import MomentTails

/-!
Appendix B.1, lines 2913–2925, regularity of the inverse slice. Classification C.
The hypothesis on vertical decay is the input from the differentiated
Fourier transform in this paper. It is not an external theorem.
-/

noncomputable section
namespace Helmholtz.Concentration.Lines
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace Vertical

def ray (z : Plane) (t : ℝ) : Plane := !₂[t * z 0, t]
def char (z : Plane) (t : ℝ) : ℂ := wave (-(z 1 * t))
def axis : Plane →L[ℝ] Plane :=
  (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).smulRight (!₂[1,0] : Plane)
def last : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1

theorem ray_diff (z : Plane) (t : ℝ) :
    HasFDerivAt (fun y => ray y t) (t • axis) z := by
  have he : (fun y => ray y t) =
      fun y => (t • axis) y + (!₂[0,t] : Plane) := by
    funext y
    ext j
    fin_cases j <;> simp [ray,axis] <;> ring
  rw [he]
  exact (t • axis).hasFDerivAt.add_const _

theorem char_norm (z : Plane) (t : ℝ) : ‖char z t‖ = 1 := by
  simp [char,wave,Complex.norm_exp]

theorem char_diff (z : Plane) (t : ℝ) :
    HasFDerivAt (fun y => char y t)
      (last.smulRight (char z t * (Complex.I * (t : ℂ)))) z := by
  let B := last.smulRight (Complex.I * (t : ℂ))
  have he (y : Plane) : char y t = Complex.exp (B y) := by
    unfold char wave
    apply congrArg Complex.exp
    simp [B,last,Complex.real_smul]
    <;> ring
  have hd := ((Complex.hasDerivAt_exp (B z)).hasFDerivAt.restrictScalars ℝ).comp z
    B.hasFDerivAt
  simp_rw [he]
  change HasFDerivAt (Complex.exp ∘ B) _ _
  convert hd using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro y
  simp [B,Complex.real_smul]
  <;> ring

def stepX (A : ℝ → ℂ) (t : ℝ) := A t * (t : ℂ)
def stepY (A : ℝ → ℂ) (t : ℝ) := A t * (Complex.I * (t : ℂ))

/-- The remaining derivative budget and the two powers reserved for
absolute integrability are kept separate from the Fourier decay index. -/
def Budget (A : ℝ → ℂ) (r D : ℕ) (M : ℝ) : Prop :=
  ∀ t : ℝ, ‖A t‖ * (1 + |t|)^(r+2) ≤ M * (1 + |t|)^D

theorem step_budget {A B : ℝ → ℂ} {r D : ℕ} {M : ℝ}
    (ha : Budget A (r+1) D M) (he : ∀ t, ‖B t‖ = ‖A t‖ * |t|) :
    Budget B r D M := by
  intro t
  rw [he]
  calc
    _ ≤ ‖A t‖ * (1 + |t|) * (1 + |t|)^(r+2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)) (by positivity)
    _ = ‖A t‖ * (1 + |t|)^(r+1+2) := by
      rw [show r+1+2 = r+2+1 by omega,pow_succ]
      ring
    _ ≤ _ := ha t

def major (M C : ℝ) (t : ℝ) := (M*C) * ((1+|t|)^2)⁻¹

theorem major_integrable (M C : ℝ) : Integrable (major M C) volume := by
  have hi : Integrable (fun t : ℝ => (1 + ‖t‖)^(-(2:ℝ))) volume :=
    integrable_one_add_norm (μ := volume) (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2)
  apply (hi.const_mul (M*C)).congr
  filter_upwards with t
  simp only [major,Real.norm_eq_abs,Real.rpow_neg (by positivity : 0 ≤ 1 + |t|),
    Real.rpow_two]

section Space

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

def Decay (G : Plane → E) (r D : ℕ) (C : ℝ) : Prop :=
  ∀ i ≤ r, ∀ ξ : Plane,
    ‖iteratedFDeriv ℝ i G ξ‖ * (1+|ξ 1|)^D ≤ C

theorem decay_diff {G : Plane → E} {r D : ℕ} {C : ℝ}
    (hg : Decay G (r+1) D C) : Decay (fderiv ℝ G) r D C := by
  intro i hi ξ
  simpa only [norm_iteratedFDeriv_fderiv] using hg (i+1) (Nat.succ_le_succ hi) ξ

def term (A : ℝ → ℂ) (G : Plane → E) (z : Plane) (t : ℝ) : E :=
  char z t • (A t • G (ray z t))

def osc (A : ℝ → ℂ) (G : Plane → E) (z : Plane) := ∫ t : ℝ, term A G z t

theorem term_cont {A : ℝ → ℂ} {G : Plane → E} (ha : Continuous A) (hg : Continuous G) :
    Continuous (fun p : Plane × ℝ => term A G p.1 p.2) := by
  have hr : Continuous (fun p : Plane × ℝ => ray p.1 p.2) := by
    have hc : Continuous (fun p : Plane × ℝ => ![p.2 * p.1 0,p.2]) := by
      apply continuous_pi
      intro j
      fin_cases j <;> simp <;> fun_prop
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp hc
  have hw : Continuous (fun p : Plane × ℝ => char p.1 p.2) := by
    unfold char wave
    fun_prop
  exact hw.smul ((ha.comp continuous_snd).smul (hg.comp hr))

theorem term_bound {A : ℝ → ℂ} {G : Plane → E} {r D : ℕ} {M C : ℝ}
    (ha : Budget A r D M) (hg : Decay G r D C) (z : Plane) (t : ℝ) :
    ‖term A G z t‖ ≤ major M C t := by
  have h₀ : ‖G (ray z t)‖ * (1+|t|)^D ≤ C := by
    have hξ : ray z t 1 = t := by simp [ray]
    simpa only [norm_iteratedFDeriv_zero,hξ] using
      hg 0 (Nat.zero_le r) (ray z t)
  have h₁ : ‖A t‖ * (1+|t|)^2 ≤ M * (1+|t|)^D :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by linarith [abs_nonneg t] : 1 ≤ 1+|t|) (by omega : 2 ≤ r+2))
      (norm_nonneg _)).trans (ha t)
  rw [term,norm_smul,char_norm,one_mul,norm_smul,major,← div_eq_mul_inv,
    le_div_iff₀ (by positivity : 0 < (1+|t|)^2)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (1+|t|)^D)
  calc
    _ = (‖A t‖ * (1+|t|)^2) * (‖G (ray z t)‖ * (1+|t|)^D) := by ring
    _ ≤ (M * (1+|t|)^D) * C :=
      mul_le_mul h₁ h₀ (by positivity) ((by positivity : 0 ≤ ‖A t‖ * (1+|t|)^2).trans h₁)
    _ = _ := by ring

theorem term_int {A : ℝ → ℂ} {G : Plane → E} {r D : ℕ} {M C : ℝ}
    (hA : Continuous A) (hG : Continuous G)
    (ha : Budget A r D M) (hg : Decay G r D C) (z : Plane) :
    Integrable (term A G z) volume := by
  have hc : Continuous (term A G z) :=
    (term_cont hA hG).comp (continuous_const.prodMk continuous_id)
  refine (major_integrable M C).mono' hc.aestronglyMeasurable ?_
  exact Eventually.of_forall (term_bound ha hg z)

theorem osc_cont {A : ℝ → ℂ} {G : Plane → E} {r D : ℕ} {M C : ℝ}
    (hA : Continuous A) (hG : Continuous G)
    (ha : Budget A r D M) (hg : Decay G r D C) :
    Continuous (osc A G) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  unfold ContinuousAt osc
  refine tendsto_integral_filter_of_dominated_convergence (major M C) ?_ ?_
    (major_integrable M C) ?_
  · exact Eventually.of_forall fun y => (term_int hA hG ha hg y).aestronglyMeasurable
  · exact Eventually.of_forall fun y => Eventually.of_forall (term_bound ha hg y)
  · refine Eventually.of_forall fun t => ?_
    have hc : Continuous (fun y => term A G y t) :=
      (term_cont hA hG).comp (continuous_id.prodMk continuous_const)
    exact hc.continuousAt

/-- The two maps used to assemble the full derivative do not depend
on the parameter z, frequency t or remaining differentiability order. -/
def alongX : (Plane →L[ℝ] E) →L[ℝ] (Plane →L[ℝ] E) :=
  (ContinuousLinearMap.compL ℝ Plane Plane E).flip axis

def alongY : E →L[ℝ] (Plane →L[ℝ] E) :=
  ContinuousLinearMap.smulRightL ℝ Plane E last

def dterm (A : ℝ → ℂ) (G : Plane → E) (z : Plane) (t : ℝ) : Plane →L[ℝ] E :=
  alongX (term (stepX A) (fderiv ℝ G) z t) + alongY (term (stepY A) G z t)

/-- Spatial differentiation costs a single power of t on each branch.
The vertical branch has sign +i since the wave is evaluated at -z₁t. -/
theorem term_diff {G : Plane → E} (hG : Differentiable ℝ G)
    (A : ℝ → ℂ) (z : Plane) (t : ℝ) :
    HasFDerivAt (fun y => term A G y t) (dterm A G z t) z := by
  have h := (char_diff z t).smul
    (((hG (ray z t)).hasFDerivAt.comp z (ray_diff z t)).const_smul (A t))
  change HasFDerivAt
    (fun y => char y t • (A t • ((G ∘ fun x => ray x t) y))) _ _
  convert h using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  simp [dterm,alongX,alongY,term,stepX,stepY,Complex.real_smul,← Complex.coe_smul]
  <;> module

theorem osc_diff {A : ℝ → ℂ} {G : Plane → E} {r D : ℕ} {M C : ℝ}
    (hA : Continuous A) (hG : Differentiable ℝ G) (hG' : Continuous (fderiv ℝ G))
    (ha : Budget A (r+1) D M) (hg : Decay G (r+1) D C)
    (z : Plane) :
    HasFDerivAt (osc A G)
      (alongX (osc (stepX A) (fderiv ℝ G) z) + alongY (osc (stepY A) G z)) z := by
  have ax : Continuous (stepX A) := by unfold stepX; fun_prop
  have ay : Continuous (stepY A) := by unfold stepY; fun_prop
  have bx : Budget (stepX A) r D M :=
    step_budget ha (by intro t; simp [stepX,norm_mul,Real.norm_eq_abs])
  have by' : Budget (stepY A) r D M :=
    step_budget ha (by intro t; simp [stepY,norm_mul,Real.norm_eq_abs])
  have gx := decay_diff hg
  have gy : Decay G r D C := fun i hi => hg i (Nat.le_succ_of_le hi)
  let X := alongX (E := E)
  let Y := alongY (E := E)
  let K := ‖X‖ + ‖Y‖
  have hi := term_int ax hG' bx gx z
  have hj := term_int ay hG.continuous by' gy z
  have hmeas : AEStronglyMeasurable (dterm A G z) volume :=
    ((X.integrable_comp hi).add (Y.integrable_comp hj)).aestronglyMeasurable
  have hb (t : ℝ) (y : Plane) : ‖dterm A G y t‖ ≤ K * major M C t := by
    let u := term (stepX A) (fderiv ℝ G) y t
    let v := term (stepY A) G y t
    change ‖X u + Y v‖ ≤ (‖X‖ + ‖Y‖) * _
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((X.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (term_bound bx gx y t) (norm_nonneg _)))
      ((Y.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (term_bound by' gy y t) (norm_nonneg _))))
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := term A G) (F' := dterm A G) (x₀ := z)
    (s := Set.univ) (bound := fun t => K * major M C t) (μ := volume)
    (univ_mem)
    (Eventually.of_forall fun y => (term_int hA hG.continuous ha hg y).aestronglyMeasurable)
    (term_int hA hG.continuous ha hg z) hmeas
    (Eventually.of_forall fun t y _ => hb t y)
    ((major_integrable M C).const_mul K)
    (Eventually.of_forall fun t y _ => term_diff hG A y t)
  have hsum : (∫ t : ℝ, dterm A G z t) =
      X (osc (stepX A) (fderiv ℝ G) z) + Y (osc (stepY A) G z) := by
    unfold dterm osc
    rw [integral_add (X.integrable_comp hi) (Y.integrable_comp hj),
      X.integral_comp_comm hi,Y.integral_comp_comm hj]
  rw [← hsum]
  exact hd

end Space

/-- Induction on r with values in arbitrary complex Banach spaces.
The x branch uses this induction at E' = Plane →L[ℝ] E, so no
differentiation of the direction vector inside the integral is assumed. -/
theorem osc_regular (r : ℕ) {D : ℕ} {M C : ℝ} :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
      [IsScalarTower ℝ ℂ E] [CompleteSpace E] {A : ℝ → ℂ} {G : Plane → E},
      Continuous A → ContDiff ℝ r G → Budget A r D M → Decay G r D C →
      ContDiff ℝ r (osc A G) := by
  induction r with
  | zero =>
    intro E _ _ _ _ _ A G hA hG ha hg
    simpa [contDiff_zero] using osc_cont hA hG.continuous ha hg
  | succ r ih =>
    intro E _ _ _ _ _ A G hA hG ha hg
    have hder : Differentiable ℝ G ∧ ContDiff ℝ r (fderiv ℝ G) := by
      simpa [Nat.cast_succ,contDiff_succ_iff_fderiv] using hG
    have hs : ContDiff ℝ r G := hG.of_le (by exact_mod_cast Nat.le_succ r)
    have hx : ContDiff ℝ r (osc (stepX A) (fderiv ℝ G)) :=
      ih (by unfold stepX; fun_prop) hder.2
        (step_budget ha (by intro t; simp [stepX,norm_mul,Real.norm_eq_abs])) (decay_diff hg)
    have hy : ContDiff ℝ r (osc (stepY A) G) :=
      ih (by unfold stepY; fun_prop) hs
        (step_budget ha (by intro t; simp [stepY,norm_mul,Real.norm_eq_abs]))
        (fun i hi => hg i (Nat.le_succ_of_le hi))
    have hd := osc_diff hA hder.1 hder.2.continuous ha hg
    have hdiff : Differentiable ℝ (osc A G) := fun z => (hd z).differentiableAt
    have heq : fderiv ℝ (osc A G) = fun z =>
        alongX (osc (stepX A) (fderiv ℝ G) z) + alongY (osc (stepY A) G z) :=
      funext fun z => (hd z).fderiv
    have hreg : ContDiff ℝ r (fderiv ℝ (osc A G)) := by
      rw [heq]
      exact ((alongX (E := E)).contDiff.comp hx).add ((alongY (E := E)).contDiff.comp hy)
    simpa [Nat.cast_succ,contDiff_succ_iff_fderiv] using And.intro hdiff hreg

end Vertical

/-- Appendix B.1. Regularity of the reconstructed function with the original
root factor both inside and outside the integral. Vertical jet decay is
an input that must be established for the constructed Fourier transform. -/
theorem inverse_regular {F : Plane → ℂ} {r D : ℕ} (hD : r+8 ≤ D)
    (hc : ContDiff ℝ r (hat F))
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ i ≤ r, ∀ ξ : Plane,
      ‖iteratedFDeriv ℝ i (hat F) ξ‖ * (1+|ξ 1|)^D ≤ C) :
    ContDiff ℝ r (reconstructed F) := by
  obtain ⟨C,_,hC⟩ := hb
  let A := fun t : ℝ => ((|t| : ℝ) : ℂ) / root
  have hA : Continuous A := by
    simp only [A,div_eq_mul_inv]
    fun_prop
  have hbudget : Vertical.Budget A r D ‖root⁻¹‖ := by
    intro t
    have h₁ : 1 ≤ 1+|t| := le_add_of_nonneg_right (abs_nonneg _)
    have he : ‖A t‖ = ‖root⁻¹‖ * |t| := by
      simp [A,div_eq_mul_inv,norm_mul,mul_comm]
    rw [he,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      _ ≤ (1+|t|) * (1+|t|)^(r+2) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
      _ = (1+|t|)^(r+2+1) := (pow_succ' _ (r+2)).symm
      _ ≤ (1+|t|)^D := pow_le_pow_right₀ h₁ (by omega)
  have hreg := Vertical.osc_regular r (C := C) hA hc hbudget hC
  have heq : inverseSlice F = fun z => root⁻¹ * Vertical.osc A (hat F) z := by
    funext z
    simp only [inverseSlice,slice,Vertical.osc,Vertical.term,Vertical.ray,Vertical.char,
      A,smul_eq_mul]
  have hi : ContDiff ℝ r (inverseSlice F) := by
    rw [heq]
    exact contDiff_const.mul hreg
  exact Complex.reCLM.contDiff.comp hi

#print axioms Vertical.ray_diff
#print axioms Vertical.char_norm
#print axioms Vertical.char_diff
#print axioms Vertical.step_budget
#print axioms Vertical.major_integrable
#print axioms Vertical.decay_diff
#print axioms Vertical.term_cont
#print axioms Vertical.term_bound
#print axioms Vertical.term_int
#print axioms Vertical.osc_cont
#print axioms Vertical.term_diff
#print axioms Vertical.osc_diff
#print axioms Vertical.osc_regular
#print axioms inverse_regular

end Helmholtz.Concentration.Lines
end
