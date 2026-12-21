import P1S5Close
import GeTravelAll

/-!
Class C. Lemma 5.9, source/main.tex 3221–3226.
A constant metric family on the reference disk controls the outer
observation disk after a homothety. The smallness cost is quadratic
in the scale, independent of the higher derivatives of the medium.
-/
noncomputable section
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation Set Metric Filter MeasureTheory
open Helmholtz.P1S5Flow
open scoped Topology NNReal ENNReal ContDiff
set_option maxHeartbeats 1400000

open Helmholtz.Concentration.BTwo.Ge
variable {B R e δ β : ℝ} {l : ℕ} {n : Medium} {u : Helmholtz.Data.Medium}
  {z w : Plane}

def pullMetric (R : ℝ) (n : Medium) : MetricFamily := fun y _ => n (R • y)

def dilation (R : ℝ) : Plane →L[ℝ] Plane := R • ContinuousLinearMap.id ℝ Plane

theorem dilation_norm (hR : 0 ≤ R) : ‖dilation R‖ ≤ R := by
  apply ContinuousLinearMap.opNorm_le_bound _ hR
  intro v
  change ‖R • v‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hR]

theorem pull_window (hr : ContDiff ℝ 3 n) (R : ℝ) : WindowC 3 (pullMetric R n) := by
  intro y _ s _
  apply NearC.of_contDiff
  change ContDiff ℝ 3 (fun t : Plane × ℝ => n (R • t.1))
  exact hr.comp (f:=fun t : Plane × ℝ => R • t.1) (by fun_prop)

theorem pull_gradient (hr : Differentiable ℝ n) (R : ℝ) (z v : Plane) :
    fderiv ℝ (familyAt (pullMetric R n) 0) z v = R * fderiv ℝ n (R • z) v := by
  change fderiv ℝ (n ∘ dilation R) z v = _
  rw [fderiv_comp z (hr _) (dilation R).differentiable.differentiableAt,(dilation R).hasFDerivAt.fderiv]
  change fderiv ℝ n (R • z) (R • v) = _
  rw [map_smul,smul_eq_mul]

theorem pull_small (hu : u ∈ smallClass l β e) (hl : 3 ≤ l)
    (hR : 1 ≤ R) (he : e * R^2 ≤ δ) :
    WindowC 3 (pullMetric R u.n) ∧ NearFlat δ (pullMetric R u.n) := by
  obtain ⟨_,hc,A,D,hD,hA,ha,_⟩ := hu
  refine ⟨pull_window ((contrast_regular hc).of_le (by exact_mod_cast hl)) R,?_⟩
  intro s _ y _ i hi
  have hi' : i ≤ l := by omega
  let f := fun z => u.n z - 1
  have hb : ‖iteratedFDeriv ℝ i f (dilation R y)‖ ≤ e := by
    refine (ha i hi' _).trans ?_
    have h0 : ∀ j ∈ Finset.range (l+1), 0 ≤ A j :=
      fun j hj => (norm_nonneg _).trans (ha j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) y)
    have ht := Finset.single_le_sum h0 (Finset.mem_range.mpr (Nat.lt_succ_of_le hi'))
    linarith
  change ‖iteratedFDeriv ℝ i (f ∘ dilation R) y‖ ≤ δ
  rw [(dilation R).iteratedFDeriv_comp_right hc y (by exact_mod_cast hi')]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (dilation_norm (zero_le_one.trans hR)) i
  refine le_trans ?_ he
  exact mul_le_mul hb (h₁.trans (pow_le_pow_right₀ hR hi)) (by positivity)
    ((norm_nonneg _).trans hb)

theorem scale_disk (hb : 1 ≤ B) (hz : ‖z‖ ≤ B) : (3*B)⁻¹ • z ∈ BTwo.K := by
  have hr : 0 < 3*B := by linarith
  rw [BTwo.K,mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rw [← div_eq_inv_mul,div_le_iff₀ hr]
  linarith

theorem pull_length (hR : 0 < R) {γ : Arc} (hγ : ContDiffOn ℝ 1 γ seg) (n : Medium) :
    length (familyAt (pullMetric R n) 0) (R⁻¹ • γ) = R⁻¹ * length n γ := by
  unfold length
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have hd := ((hγ.differentiableOn (by norm_num) t ht).hasDerivWithinAt.const_smul R⁻¹)
  have hv := hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  simp only [familyAt,pullMetric,Pi.smul_apply,smul_inv_smul₀ hR.ne',spd,hv,
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
  ring

theorem pull_lower (hb : 1 ≤ B) {γ : Arc} (hγ : Admissible B z w γ) (n : Medium) :
    3*B * travel (pullMetric (3*B) n) ((3*B)⁻¹ • z) ((3*B)⁻¹ • w) 0 ≤ length n γ := by
  have hr : 0 < 3*B := by linarith
  have hp : BTwo.path ((3*B)⁻¹ • z) ((3*B)⁻¹ • w) ((3*B)⁻¹ • γ) := by
    refine ⟨contDiffOn_const.smul hγ.1,?_,?_,?_⟩
    · simp [hγ.2.1]
    · simp [hγ.2.2.1]
    intro t ht
    exact scale_disk hb (mem_closedBall_zero_iff.mp (hγ.2.2.2 ht))
  rw [mul_comm,← le_div_iff₀ hr,div_eq_inv_mul,← pull_length hr hγ.1]
  exact csInf_le (BTwo.values_lower _ _ _) (hp.member _)

#print axioms dilation_norm
#print axioms pull_window
#print axioms pull_gradient
#print axioms pull_small
#print axioms scale_disk
#print axioms pull_length
#print axioms pull_lower
end Helmholtz.Concentration.P1S5Geometry
end
