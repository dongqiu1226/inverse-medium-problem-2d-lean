import NextB2NormalSplit

/-! The normal regularity field of InverseChartE. This step uses
only the uniform expansion and ordinary multiplier jets. In particular,
no information on the unknown error operator is supplied as a bound. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel
open Helmholtz.P1S5Polar (Coeffs)
open Helmholtz.P1S5Symbol (Symbol realLift)
open Helmholtz.P1RayFourier (unit_integrable)
open Helmholtz.Nontrapping (mediumDifference difference_integrable)
open MeasureTheory Filter FourierTransform Set
set_option maxHeartbeats 2400000

variable {s : Survey} {S : Set Medium} {a b : Medium} {g : Coeffs} {R B C D c : ℝ}

structure Symbols (s : Survey) (a : Medium) (D : ℝ) : Prop where
  reciprocal : Symbol (HalfOrder.reciprocal s a) D
  sigma : Symbol (HalfOrder.sigma s a) D
  outer : Symbol (outerC s a) D

theorem product_int {p f : SpectrumE} (hp : Symbol p D) (hf : Integrable f) :
    Integrable (fun x => f x*p x) := by
  obtain ⟨L,hl⟩ := hp.2.1.exists_bound_of_continuous hp.1.continuous
  refine (hf.norm.mul_const L).mono'
    (hf.aestronglyMeasurable.mul hp.1.continuous.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hl x) (norm_nonneg _)

theorem positive_sub {F G : SpectrumE} (h : MassE F positiveE B) (k : MassE G positiveE C) :
    MassE (F-G) positiveE (B+C) := by
  have hm : Measurable (F-G) := h.meas.sub k.meas
  apply (positive_iff hm).mp
  refine (((positive_iff h.meas).mpr h).add ((positive_iff k.meas).mpr k)).transfer
    (fun _ => by unfold rootMass;positivity)
    (weight_continuous.measurable.sqrt.mul hm.norm) ?_
  filter_upwards with ξ
  simp only [rootMass,Pi.sub_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.sqrt_nonneg _)

theorem positive_grow {F : SpectrumE} (h : MassE F positiveE B) (hle : B ≤ C) :
    MassE F positiveE C :=
  (positive_iff h.meas).mp (((positive_iff h.meas).mpr h).enlarge hle)

def remCost (s : Survey) (C D : ℝ) :=
  κ*((1+cost D)*(23*M (cover C (2*radiusMid s))))

theorem remainder (hk : SmoothKernel s g C) (hp : Symbols s a D) (hd : 0 ≤ D)
    (b : Medium) (j : Fin 2) :
    MassE (dSymbolE j * 𝓕 (corrected s a (hk.regular.bound.act (contrast a b))))
      positiveE (remCost s C D*weakError a b) := by
  have hv := (show P1S5Gain.Inside 1 (contrast a b) from contrast_supported a b).integrable
  have hi := lift_integrable (hk.regular.bound.l1 hv)
  have hs := three_product hp.outer hd hi (strong_three hk.regular hk.estimates hv)
  have hm := (hat_cont (product_int hp.outer hi)).measurable
  rw [remCost,weakError,mul_assoc κ,mul_assoc (1+cost D)]
  exact three_direction hm hs j

theorem normal_family (s : Survey) (S : Set Medium) (hR : s.D ≤ R) (hc : 0 < c)
    (hd : 0 ≤ D) (hp : ∀ a ∈ S, Symbols s a D)
    (hg : ∀ a ∈ S, ∃ g : Coeffs, g.OnDisk R c B ∧ FullIdentityE s a g) :
    ∃ K : ℝ, 0 < K ∧ ∀ C ≥ K, ∀ a ∈ S,
      NormalRegularityE s a S C (weightOut s a) := by
  obtain ⟨L,_,hk⟩ := uniform_kernel s hR hc B
  obtain ⟨P,hP,hcomm⟩ := weighted_gain hd
  refine ⟨2*(P+|remCost s L D|),by positivity,?_⟩
  intro C hC a ha b _ j
  obtain ⟨g,hs,hg'⟩ := hg a ha
  have hu := hk g hs
  have hw := hp a ha
  have hv := contrast_supported a b
  obtain ⟨q,hq,hqs,_⟩ := P1S5Symbol.weight_exists a (contrast a b) hv
  have hscaled : Scaled a (contrast a b) q := hq
  have hqint : Integrable (realLift q : Plane → ℂ) := unit_integrable (complex_supported hqs)
  have hqm : Measurable (realLift q : Plane → ℂ) := (Lp.stronglyMeasurable _).measurable
  have hbr := hcomm _ _ hv hqs _ _ hw.reciprocal hw.sigma (scaled_sigma hv hscaled)
  have hmain := principal_gain hw.reciprocal hd hqint hqm
    (hat_cont (difference_integrable a b)).measurable (scaled_recover hscaled) hbr j
  have herr := remainder hu hw hd b j
  let f := principal (reciprocal s a) (realLift q)
  let r := corrected s a (hu.regular.bound.act (contrast a b))
  have hi : Integrable f := principal_int hw.reciprocal hqint hqm
  have hr : Integrable r := product_int hw.outer (lift_integrable
    (hu.regular.bound.l1 (show P1S5Gain.Inside 1 (contrast a b) from hv).integrable))
  have he : 𝓕 (normalSourceE s a b (weightOut s a)) = 𝓕 f + 𝓕 r := by
    rw [funext (Real.fourier_congr_ae (source_eq hR hc hs hg' hu hw.reciprocal hqs hscaled))]
    exact VectorFourier.fourierIntegral_add Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi hr
  have he' : dSymbolE j * primitiveErrorE (𝓕 (mediumDifference a b)) (𝓕 f + 𝓕 r) =
      dSymbolE j * primitiveErrorE (𝓕 (mediumDifference a b)) (𝓕 f) - dSymbolE j * 𝓕 r := by
    funext ξ
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply,primitiveErrorE]
    ring
  rw [he,he']
  refine positive_grow (positive_sub hmain herr) ?_
  change P*weakError a b + remCost s L D*weakError a b ≤ C*weakError a b/2
  have ht : P+remCost s L D ≤ C/2 := by linarith [le_abs_self (remCost s L D)]
  exact (show _ = (P+remCost s L D)*weakError a b by ring).trans_le
    ((mul_le_mul_of_nonneg_right ht (weak_nonneg _ _)).trans_eq (by ring))

end Helmholtz.Simple.Upper.HalfOrder
end
