import CircularOverlap

/-!
Lemma 5.1. Two-angle Parseval for the data arising from the same
bilinear response and absolutely summable internal angular modes.
The limit is over all finite rectangles I × I ordered by inclusion.
-/
noncomputable section
namespace Helmholtz.Simple.CircularData
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real
open Helmholtz.Simple.PhaseLift
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def areaEnergy (F : Signal) := ∫ z, ‖F z.1 z.2‖^2 ∂angularArea
def absSum (A : ℤ → E) := ∑' i, ‖A i‖

theorem measurement_cont (B : Response E) {g f : ℝ → E}
    (hg : Continuous g) (hf : Continuous f) (c : ℂ) :
    Continuous (Function.uncurry (measurement B g f c)) :=
  continuous_const.mul ((B.continuous.comp (hg.comp continuous_fst)).clm_apply
    (hf.comp continuous_snd))

theorem partial_cont (A : ℤ → E) (I : Finset ℤ) : Continuous (partialField A I) :=
  continuous_finsetSum _ (fun i _ => (character_cont (-i)).smul continuous_const)

theorem partial_bound {A : ℤ → E} (ha : Summable (fun i => ‖A i‖))
    (I : Finset ℤ) (t : ℝ) : ‖partialField A I t‖ ≤ absSum A := by
  unfold partialField
  refine (norm_sum_le _ _).trans ?_
  simp only [sectionMode,norm_smul,character_norm,one_mul]
  exact ha.sum_le_tsum I (fun _ _ => norm_nonneg _)

theorem partial_converges {g : ℝ → E} {A : ℤ → E} (hg : Expansion g A) (t : ℝ) :
    Tendsto (fun I : Finset ℤ => partialField A I t) atTop (𝓝 (g t)) := hg.2.2 t

theorem reconstruct (B : Response E) {g f : ℝ → E} {G F : ℤ → E}
    (hg : Expansion g G) (hf : Expansion f F) (c : ℂ) (I : Finset ℤ) :
    reconstruction (measurement B g f c) I =
      Function.uncurry (measurement B (partialField G I) (partialField F I) c) := by
  funext z
  have h (i j : ℤ) : atom (measurement B g f c) i j z =
      c * B (sectionMode G i z.1) (sectionMode F j z.2) := by
    rw [atom,entry_modes B hg hf,neg_neg]
    simp only [sectionMode,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    have hpc := period_ne
    field_simp
    <;> ring
  change _ = c * B (partialField G I z.1) (partialField F I z.2)
  unfold reconstruction
  simp only [h,partialField,map_sum,
    ContinuousLinearMap.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

set_option maxHeartbeats 1200000 in
theorem parseval (B : Response E) {g f : ℝ → E} {G F : ℤ → E}
    (hg : Expansion g G) (hf : Expansion f F) (c : ℂ) :
    Tendsto (fun I : Finset ℤ => block I (measurement B g f c)) atTop
      (𝓝 (areaEnergy (measurement B g f c))) := by
  let Z := measurement B g f c
  let P := fun I => reconstruction Z I
  have hc : Continuous (Function.uncurry Z) := measurement_cont B hg.1 hf.1 c
  let C := ‖c‖ * (‖B‖ * absSum G * absSum F)
  have hC : 0 ≤ C := by
    have hG : 0 ≤ absSum G := tsum_nonneg (fun _ => norm_nonneg _)
    have hF : 0 ≤ absSum F := tsum_nonneg (fun _ => norm_nonneg _)
    unfold C
    positivity
  have hP (I : Finset ℤ) (z : ℝ × ℝ) : ‖P I z‖ ≤ C := by
    unfold P Z
    rw [reconstruct B hg hf]
    change ‖c * B (partialField G I z.1) (partialField F I z.2)‖ ≤ _
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left
      (((B (partialField G I z.1)).le_opNorm _).trans ?_) (norm_nonneg _)
    exact mul_le_mul
      ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (partial_bound hg.2.1 I z.1) (norm_nonneg _)))
      (partial_bound hf.2.1 I z.2) (norm_nonneg _) (mul_nonneg (norm_nonneg B)
        (tsum_nonneg (fun _ => norm_nonneg _)))
  have ht (z : ℝ × ℝ) : Tendsto (fun I => P I z) atTop (𝓝 (Z z.1 z.2)) := by
    have hG := partial_converges hg z.1
    have hF := partial_converges hf z.2
    unfold P Z
    simp_rw [reconstruct B hg hf]
    have hcB : Continuous (fun p : E × E => c * B p.1 p.2) :=
      continuous_const.mul ((B.continuous.comp continuous_fst).clm_apply continuous_snd)
    exact (hcB.tendsto _).comp (hG.prodMk_nhds hF)
  have hlim : Tendsto (fun I => ∫ z, overlap Z (P I) z ∂angularArea)
      atTop (𝓝 (areaEnergy Z)) := by
    unfold areaEnergy
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C*C) ?_ ?_
      (angular_mem continuous_const) ?_
    · filter_upwards with I
      have hp : Continuous (P I) := by
        unfold P Z
        rw [reconstruct B hg hf]
        exact measurement_cont B (partial_cont _ _) (partial_cont _ _) c
      exact (overlap_cont hc hp).aestronglyMeasurable
    · filter_upwards with I
      filter_upwards with z
      have hz : ‖Z z.1 z.2‖ ≤ C :=
        le_of_tendsto (ht z).norm (Filter.Eventually.of_forall fun J => hP J z)
      rw [overlap,Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul,Complex.norm_conj]
      exact mul_le_mul (hP I z) hz (norm_nonneg _) hC
    · filter_upwards with z
      have hfun : Continuous (fun y : ℂ => (conj y * Z z.1 z.2).re) :=
        Complex.continuous_re.comp (continuous_star.mul continuous_const)
      have he : (conj (Z z.1 z.2) * Z z.1 z.2).re = ‖Z z.1 z.2‖^2 := by
        rw [Complex.sq_norm,Complex.normSq_apply]
        simp [Complex.mul_re]
        <;> ring
      rw [← he]
      exact (hfun.tendsto _).comp (ht z)
  unfold P at hlim
  simp_rw [finite_overlap hc] at hlim
  exact hlim

theorem energy_box {F : Signal} (hc : Continuous (Function.uncurry F)) :
    areaEnergy F = boxMass (2*π) (signalMass F) := by
  have hi : Integrable (fun z : ℝ × ℝ => ‖F z.1 z.2‖^2) (angles.prod angles) := angular_mem (hc.norm.pow 2)
  unfold areaEnergy boxMass signalMass angularArea
  rw [integral_prod _ hi]
  simp only [angles,intervalIntegral.integral_of_le (show (0:ℝ) ≤ 2*π from period_pos.le)]

#print axioms measurement_cont
#print axioms partial_cont
#print axioms partial_bound
#print axioms partial_converges
#print axioms reconstruct
#print axioms parseval
#print axioms energy_box
end Helmholtz.Simple.CircularData
end
