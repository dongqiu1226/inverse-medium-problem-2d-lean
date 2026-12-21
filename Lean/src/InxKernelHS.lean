import InxSynthesis
import InxFiniteHS

/-!
Paper 1453. The HS norm uses the supremum over all finite orthonormal
systems. This proof works on the physical circle with measure R dθ,
including the source and receiver weights, not on a sampled matrix.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Simple.CircularData Helmholtz.AngularHS
open Helmholtz.Instability.FirstBorn.Kernels

theorem circle_norm_sq {R : ℝ} (x : CircleSpace R) :
    ‖x‖^2 = ∫ t, ‖x t‖^2 ∂radiusArc R := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).mp
    (Lp.memLp x)
  have he : ((∫ t, ‖x t‖^2 ∂radiusArc R : ℝ) : ℂ) =
      ∫ t, ((‖x t‖^2 : ℝ) : ℂ) ∂radiusArc R := by
    first
    | exact (Complex.ofRealCLM.integral_comp_comm hi).symm
    | exact Complex.ofRealCLM.integral_comp_comm hi
  apply Complex.ofReal_injective
  rw [he,norm_sq_as_inner,MeasureTheory.L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ (norm_sq_as_inner (x t)).symm)

theorem kernel_row {R : ℝ} {K : ℝ → ℂ} (hk : Continuous K) :
    ∃ v : CircleSpace R, ‖v‖^2 = (∫ α, ‖K α‖^2 ∂radiusArc R) ∧
      ∀ f : CircleSpace R, inner ℂ v f = ∫ α, K α * f α ∂radiusArc R := by
  have hc : Continuous (fun α ↦ conj (K α)) := by fun_prop
  have hm : MemLp (fun α ↦ conj (K α)) 2 (radiusArc R) := by
    refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ?_
    have hi : Integrable (fun α ↦ ‖conj (K α)‖^2) arc :=
      ((hc.norm.pow 2).integrableOn_Icc (a := 0) (b := 2*π)).mono_set Ioc_subset_Icc_self
    exact hi.smul_measure ENNReal.ofReal_ne_top
  let v := hm.toLp _
  have hv : ∀ᵐ t ∂radiusArc R, v t = conj (K t) := hm.coeFn_toLp
  refine ⟨v,?_,?_⟩
  · rw [circle_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [hv] with t ht
    rw [ht,Complex.norm_conj]
  · intro f
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv] with t ht
    rw [complex_pair,ht]
    simp

def boundaryEnergy (R : ℝ) (K : ℝ → ℝ → ℂ) :=
  ∫ z, ‖K z.1 z.2‖^2 ∂((radiusArc R).prod (radiusArc R))

theorem kernel_integral {R : ℝ} (hR : 0 < R) {K : ℝ → ℝ → ℂ}
    (hk : Continuous (Function.uncurry K)) :
    Integrable (fun β ↦ ∫ α, ‖K β α‖^2 ∂radiusArc R) (radiusArc R) ∧
    boundaryEnergy R K = ∫ β, ∫ α, ‖K β α‖^2 ∂radiusArc R ∂radiusArc R := by
  letI := finite_radius R
  have hi : Integrable (fun z : ℝ × ℝ ↦ ‖K z.1 z.2‖^2)
      ((radiusArc R).prod (radiusArc R)) := by
    rw [boundary_pair hR.le]
    exact (angular_mem (hk.norm.pow 2)).smul_measure ENNReal.ofReal_ne_top
  have hu := ((integrable_prod_iff hi.aestronglyMeasurable).mp hi).2
  refine ⟨?_,integral_prod _ hi⟩
  simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hu

theorem finite_kernel {R : ℝ} (hR : 0 < R)
    {K : ℝ → ℝ → ℂ} (hk : Continuous (Function.uncurry K))
    {T : CircleSpace R →L[ℂ] CircleSpace R} (ht : IsBoundaryKernel T K)
    {n : ℕ} {e : Fin n → CircleSpace R} (he : UnitFamily e) :
    columnMass T e ≤ boundaryEnergy R K := by
  have h₀ (j : Fin n) : Integrable (fun β ↦ ‖T (e j) β‖^2) (radiusArc R) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp (T (e j)))
  have ha : ∀ᵐ β ∂radiusArc R, ∀ j, T (e j) β =
      ∫ α, K β α * (e j) α ∂radiusArc R := ae_all_iff.mpr fun j ↦ ht (e j)
  obtain ⟨hi,hk'⟩ := kernel_integral hR hk
  rw [hk',columnMass]
  simp_rw [circle_norm_sq]
  rw [← integral_finsetSum _ (fun j _ ↦ h₀ j)]
  refine integral_mono_ae (integrable_finsetSum _ (fun j _ ↦ h₀ j)) hi ?_
  filter_upwards [ha] with β hb
  have hc : Continuous (K β) := hk.comp (continuous_const.prodMk continuous_id)
  obtain ⟨v,hv,hw⟩ := kernel_row (R := R) hc
  simp_rw [hb,← hw,← hv]
  exact bessel_right he v

theorem kernel_hs {R : ℝ} (hR : 0 < R)
    {K : ℝ → ℝ → ℂ} (hk : Continuous (Function.uncurry K))
    {T : CircleSpace R →L[ℂ] CircleSpace R} (ht : IsBoundaryKernel T K) :
    FiniteHS T ∧ hsNorm T ≤ Real.sqrt (boundaryEnergy R K) :=
  bound_of_columns fun _ _ he ↦ finite_kernel hR hk ht he

theorem star_hs {ν : Measure Helmholtz.Concentration.Plane} [IsFiniteMeasure ν] {R k : ℝ}
    (hR : 0 < R) {S T : EndField ν}
    {p : ℝ → Field ν} (hp : Continuous p)
    {W₁ W₂ : CircleSpace R →L[ℂ] Field ν}
    (h₁ : Synthesizes R (Wcol k S p) W₁) (h₂ : Synthesizes R (Wcol k T p) W₂)
    (M : EndField ν) :
    FiniteHS (sandwiched W₁ M W₂) ∧
    hsNorm (sandwiched W₁ M W₂) ≤ Real.sqrt (starEnergy k R M S T p) := by
  have hc : Continuous (Function.uncurry (starKernel k M S T p)) :=
    ((Wcol_cont k S hp).comp continuous_fst).inner
      (M.continuous.comp ((Wcol_cont k T hp).comp continuous_snd))
  exact kernel_hs hR hc (star_representation hp h₁ h₂ M)

#print axioms circle_norm_sq
#print axioms kernel_row
#print axioms kernel_integral
#print axioms finite_kernel
#print axioms kernel_hs
#print axioms star_hs

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
