import ScSpectralVolume

/-!
Lemma 4.8, lines 1232–1245. Fubini for the actual time
kernel tested on an arbitrary L² function. The h/(2π)
coefficient is retained at the pointwise norm step.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def sliceAction (W V : Kernel) (x : Plane) (f : Signal) (t : ℝ) :=
  ∫ y : Plane, W t x y * V (-t) x y * f y

def sliceCoefficient (h : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℂ :=
  ((h/(2*Real.pi):ℝ):ℂ) * (a t:ℂ)

def sliceMass (T : ℝ) := (volume (Icc (-T) T)).toReal

variable {W V : Kernel} {S : Set Plane} {a : ℝ → ℝ} {h T : ℝ}

theorem slice_continuous (ha : Continuous a) (hw : joint W) (hv : joint V)
    (h : ℝ) (x : Plane) :
    Continuous (fun z : Plane × ℝ ↦ pieceIntegrand h a W V x z.1 z.2) := by
  unfold joint at hw hv
  have hc : Continuous (fun z : Plane × ℝ ↦ (x,z.1)) := continuous_const.prodMk continuous_fst
  exact ((continuous_const.mul (Complex.continuous_ofReal.comp
    (ha.comp continuous_snd))).mul (hw.comp (continuous_snd.prodMk hc))).mul
      (hv.comp (continuous_snd.neg.prodMk hc))

theorem slice_fubini (ha : Continuous a) (hw : joint W) (hv : joint V)
    (hs : IsCompact S) (hS : ∀ t, supportedPair S (W t))
    (h T : ℝ) (x : Plane) (f : Signal) :
    IntegrableOn (fun t ↦ sliceCoefficient h a t * sliceAction W V x f t) (Icc (-T) T) ∧
      (∫ y, piece h T a W V x y * f y) =
        ∫ t in Icc (-T) T, sliceCoefficient h a t * sliceAction W V x f t := by
  classical
  let F := fun z : Plane × ℝ ↦ pieceIntegrand h a W V x z.1 z.2
  have hc : Continuous F := slice_continuous ha hw hv h x
  obtain ⟨B,hB⟩ := (hs.prod (isCompact_Icc : IsCompact (Icc (-T) T))).exists_bound_of_continuousOn
    hc.continuousOn
  let G := fun z : Plane × ℝ ↦ F z * f z.1
  let μ := (volume : Measure ℝ).restrict (Icc (-T) T)
  have hm : StronglyMeasurable G :=
    hc.stronglyMeasurable.mul ((Lp.stronglyMeasurable f).comp_measurable measurable_fst)
  have hi : Integrable (S.indicator (fun y ↦ ‖f y‖)) := by
    have hcut : Integrable (fun y ↦ mask S hs.measurableSet f y) := by
      apply cutoff_l1 hs
      filter_upwards [mask_ae S hs.measurableSet f] with y hy
      intro hx
      rw [hy,indicator_of_notMem hx]
    apply hcut.norm.congr
    filter_upwards [mask_ae S hs.measurableSet f] with y hy
    by_cases he : y ∈ S <;> simp [hy,Set.indicator,he]
  have hu : Integrable G ((volume : Measure Plane).prod μ) := by
    have hconst : Integrable (fun _ : ℝ ↦ B) μ := continuous_const.continuousOn.integrableOn_compact
      isCompact_Icc
    refine (hi.mul_prod hconst).mono' hm.aestronglyMeasurable ?_
    have hT : ∀ᵐ t ∂μ, t ∈ Icc (-T) T := ae_restrict_mem measurableSet_Icc
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hT] with z hz
    by_cases hy : z.1 ∈ S
    · rw [indicator_of_mem hy]
      unfold G
      rw [norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (hB z ⟨hy,hz⟩) (norm_nonneg _)
    simp [G,F,pieceIntegrand,hS z.2 x z.1 (Or.inr hy),hy]
  have he (t : ℝ) :
      (∫ y : Plane, G (y,t)) = sliceCoefficient h a t * sliceAction W V x f t := by
    rw [sliceAction,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [G,F,sliceCoefficient,pieceIntegrand,mul_assoc]
  constructor
  · simp_rw [← he]
    exact hu.integral_prod_right
  simp_rw [← he]
  refine Eq.trans ?_ (integral_integral_swap hu)
  apply integral_congr_ae
  filter_upwards with y
  simp only [piece,G,F,integral_mul_const]


theorem slice_norm {D A : ℝ} (hh : 0 < h) (hD : 0 ≤ D)
    (ha : Continuous a) (hw : joint W) (hv : joint V)
    (hs : IsCompact S) (hS : ∀ t, supportedPair S (W t))
    (hd : ∀ t ∈ Icc (-T) T, |a t| ≤ D)
    (x : Plane) (f : Signal) (hp : 0 ≤ A)
    (hb : ∀ t ∈ Icc (-T) T, a t ≠ 0 → ‖sliceAction W V x f t‖ ≤ A) :
    ‖∫ y, piece h T a W V x y*f y‖ ≤ sliceMass T * (h/(2*Real.pi)*D*A) := by
  obtain ⟨hi,he⟩ := slice_fubini ha hw hv hs hS h T x f
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ _ : ℝ in Icc (-T) T, h/(2*Real.pi)*D*A := by
      apply integral_mono_ae hi.norm (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      by_cases hz : a t = 0
      · simp only [sliceCoefficient,hz,Complex.ofReal_zero,mul_zero,zero_mul,norm_zero]
        positivity
      rw [norm_mul,sliceCoefficient,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < h/(2*Real.pi)),Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hd t ht) (by positivity))
        (hb t ht hz) (norm_nonneg _) (by positivity)
    _ = _ := by rw [setIntegral_const,smul_eq_mul]; rfl

#print axioms slice_continuous
#print axioms slice_fubini
#print axioms slice_norm

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
