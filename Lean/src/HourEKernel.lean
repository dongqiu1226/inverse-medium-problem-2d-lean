import LocalPairBridge

/-! Single-frequency lower bounds (main.tex 2124–2143).
On a circle the same primitive controls a direction window and a
translated difference window. The constants include the arc-length
Jacobian. Neither the two preimages nor a choice at the seam enter. -/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Set MeasureTheory Filter Helmholtz.Data
open Helmholtz.P1ChordArea (Pair)
open Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Interfaces.RayCompactness (boundaryMeasure)
open Helmholtz.Interfaces.RayForms (boundary_finite)
open scoped Real
set_option maxHeartbeats 1800000

def windowE (z : ℝ) := 1/(1+z^2)

theorem windowE_pos (z : ℝ) : 0 < windowE z := by unfold windowE; positivity

theorem windowE_le (z : ℝ) : windowE z ≤ 1 := by
  unfold windowE
  exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg z])

def angleE (B x y : ℝ) := (x/B+y/B)/2

def primE (B N c x y : ℝ) :=
  (2*B) * (Real.cos (angleE B x y) *
    Real.arctan (N*Real.sin (angleE B x y)-c))

def rateE (N c t : ℝ) :=
  N*Real.cos t^2*windowE (N*Real.sin t-c) -
    Real.sin t*Real.arctan (N*Real.sin t-c)

variable {B N c : ℝ}

theorem primE_deriv (hB : 0 < B) (N c x y : ℝ) :
    HasDerivAt (primE B N c x) (rateE N c (angleE B x y)) y := by
  have h : HasDerivAt (angleE B x) ((1/B)/2) y :=
    (((hasDerivAt_id' y).div_const B).const_add (x/B)).div_const 2
  have hs := (Real.hasDerivAt_sin _).comp y h
  have hc := (Real.hasDerivAt_cos _).comp y h
  have ha := (Real.hasDerivAt_arctan _).comp y ((hs.const_mul N).sub_const c)
  convert (hc.mul ha).const_mul (2*B) using 1 <;> try rfl
  simp only [Function.comp_apply,rateE,windowE,one_div]
  field_simp <;> ring

theorem atanE_abs (t : ℝ) : |Real.arctan t| ≤ π/2 := by
  apply abs_le.mpr
  constructor <;> linarith [Real.neg_pi_div_two_lt_arctan t,Real.arctan_lt_pi_div_two t]

theorem primE_abs (hB : 0 < B) (N c x y : ℝ) : |primE B N c x y| ≤ π*B := by
  unfold primE
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*B),abs_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (Real.abs_cos_le_one _) (atanE_abs _)
    (abs_nonneg _) zero_le_one) (by positivity : 0 ≤ 2*B)).trans_eq ?_
  ring

theorem windowE_majorant (hn : 1 ≤ N) (hc : |c| ≤ N/2) (t : ℝ) :
    N * windowE (N*Real.sin t-c) ≤ 2*rateE N c t + (π+4) := by
  have hp : 0 < N := by linarith
  let r := N*Real.sin t-c
  have hc2 := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at hc2
  have hs : N^2*Real.sin t^2 ≤ 2*r^2+N^2/2 := by
    unfold r
    nlinarith [sq_nonneg (N*Real.sin t-2*c)]
  have hcos : N^2 ≤ 2*N^2*Real.cos t^2+4*r^2 := by
    nlinarith [congrArg (fun x : ℝ => N^2*x) (Real.sin_sq_add_cos_sq t)]
  have hh : N ≤ 2*N*Real.cos t^2+4*(1+r^2) := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg r)]
  have hquot : N*windowE r ≤ 2*(N*Real.cos t^2*windowE r)+4 := by
    have h := mul_le_mul_of_nonneg_right hh (windowE_pos r).le
    rw [add_mul,mul_assoc (4:ℝ),show (1+r^2)*windowE r = 1 by
      unfold windowE; field_simp] at h
    linarith
  have hab := mul_le_mul (Real.abs_sin_le_one t) (atanE_abs r) (abs_nonneg _) zero_le_one
  rw [← abs_mul] at hab
  unfold rateE
  change N*windowE r ≤ 2*(N*Real.cos t^2*windowE r - Real.sin t*Real.arctan r) + _
  linarith [(le_abs_self _).trans hab]

def rowCostE (B : ℝ) := 4*π*B + (2*π*B)*(π+4)

theorem windowE_row_general (hB : 0 < B) (hn : 1 ≤ N) (hc : |c| ≤ N/2) (x : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    (∫ y in Ico (0:ℝ) L, windowE (N*Real.sin (angleE B x y)-c)) ≤
      (4*π*B + L*(π+4))/N := by
  let f := fun y => windowE (N*Real.sin (angleE B x y)-c)
  let g := fun y => rateE N c (angleE B x y)
  have hf : Continuous f := by
    unfold f windowE angleE
    exact continuous_const.div (by fun_prop) (fun _ => by positivity)
  have hg : Continuous g := by
    unfold g rateE
    exact ((continuous_const.mul (by unfold angleE; fun_prop)).mul hf).sub
      (by unfold angleE; fun_prop)
  have hi := hg.intervalIntegrable (μ:=volume) 0 L
  have he : (∫ y in (0:ℝ)..L, g y) = primE B N c x L - primE B N c x 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => primE_deriv hB N c x y) hi
  rw [intervalIntegral.integral_of_le hL] at he
  rw [integral_Ico_eq_integral_Ioc]
  apply (le_div_iff₀ (show 0 < N by linarith)).mpr
  change (∫ y in Ioc (0:ℝ) L, f y) * N ≤ _
  rw [mul_comm,← integral_const_mul]
  have hi' : IntegrableOn g (Ioc 0 L) := hi.1
  have hj : IntegrableOn (fun _ : ℝ => π+4) (Ioc 0 L) := integrable_const _
  refine (integral_mono ((hf.intervalIntegrable (μ:=volume) 0 L).1.const_mul N)
    ((hi'.const_mul 2).add hj) (fun y => windowE_majorant hn hc (angleE B x y))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi'.const_mul 2) hj,integral_const_mul,he,setIntegral_const,
    smul_eq_mul,Measure.real,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hL]
  have h₁ := (abs_le.mp (primE_abs hB N c x L)).2
  have h₂ := (abs_le.mp (primE_abs hB N c x 0)).1
  linarith

theorem windowE_row (hB : 0 < B) (hn : 1 ≤ N) (hc : |c| ≤ N/2) (x : ℝ) :
    (∫ y in Ico (0:ℝ) (2*π*B), windowE (N*Real.sin (angleE B x y)-c)) ≤
      rowCostE B/N :=
  windowE_row_general hB hn hc x (by positivity)

def envelopeE (B N : ℝ) (x : Pair) :=
  Real.sqrt (windowE (N*Real.sin (angleE B x.1 x.2)))

theorem envelopeE_sq (B N : ℝ) (x : Pair) :
    envelopeE B N x ^ 2 = windowE (N*Real.sin (angleE B x.1 x.2)) :=
  Real.sq_sqrt (windowE_pos _).le

def massCostE (B : ℝ) := 2*π*B*rowCostE B

theorem envelopeE_mass (hB : 0 < B) (hn : 1 ≤ N) :
    Integrable (fun x => envelopeE B N x ^ 2) (observedMeasure B) ∧
    (∫ x, envelopeE B N x ^ 2 ∂observedMeasure B) ≤ massCostE B/N := by
  letI : IsFiniteMeasure (boundaryMeasure B) := boundary_finite B
  let f := fun x : Pair => windowE (N*Real.sin (angleE B x.1 x.2))
  have hf : Continuous f := by
    unfold f windowE angleE
    exact continuous_const.div (by fun_prop) (fun _ => by positivity)
  have hi : Integrable f (boundaryMeasure B) :=
    (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (show 0 < f x from windowE_pos _)]
      exact windowE_le _)
  simp_rw [envelopeE_sq]
  refine ⟨hi.integrableOn,(setIntegral_le_integral hi
    (Eventually.of_forall fun x => (windowE_pos _).le)).trans ?_⟩
  let I := Ico (0:ℝ) (2*π*B)
  let μ := volume.restrict I
  have hμ : boundaryMeasure B = μ.prod μ := by
    unfold μ I boundaryMeasure
    rw [Measure.prod_restrict,Measure.volume_eq_prod]
  rw [hμ] at hi ⊢
  rw [integral_prod _ hi]
  have hj : Integrable (fun _ : ℝ => rowCostE B/N) μ := integrable_const _
  refine (integral_mono hi.integral_prod_left hj ?_).trans ?_
  · intro x
    simpa only [sub_zero] using windowE_row hB hn
      (show |(0:ℝ)| ≤ N/2 by rw [abs_zero]; linarith) x
  · change (∫ _ in I, rowCostE B/N) ≤ _
    rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal (by positivity)]
    unfold massCostE
    exact le_of_eq (by ring)
end Helmholtz.P1S5Flow.Perturb
end
