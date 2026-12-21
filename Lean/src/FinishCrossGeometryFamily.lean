import FinishCrossGeometryRay
import FinishCrossGeometryHS
import FinishB1Section
import WFB3FinishIndependence
import WFB3FinishBand

/-!
Class C, main.tex 225–234, 1439–1447, 1449–1635, 1751–1760, 1852–1864. The prior and the smooth
approximating family share a collar, the physical forward map, the
normalized Green kernel, and the X-ray estimate. The finite-order
WKB construction and clipping are only requested on the smooth
family. The original prior is never required to be C⁵.
-/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open MeasureTheory Set Metric
open Helmholtz.Data (Medium Plane Forward)
open Helmholtz.Interfaces (SimpleFamily incomingMeasure negativeHalf)
open Helmholtz.Interfaces.RayForms (actualFlow actualExit rayIntegral raySize lemma_5_5_at_collar)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.HourD (ClassicalFacts CoreOptics BesselNormalization geometry_simple)
open Helmholtz.Simple.Diff.Regularization (FixedIncident differentiableMedia SimpleLimits
  family_of_limits physical_restrict dense_of_approx data_limit one_map)
open Helmholtz.Simple.Diff.Smoothing (Approx SmoothBound simple_open smooth_family_exact)
open Helmholtz.Instability.P1HS.Cone.Source (ExteriorExpansion)
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Simple.Upper.Uniform (ArcEstimate HilbertSchmidtEstimate lemma_5_7_hilbert_schmidt
  DiskContrast diskLebesgue diskOne diskExtension disk_extension_ae disk_extension_supported)
open Helmholtz.Optimality.AngularParity.Disk.Wide (PhysicalSynthesis lemma_5_1)
open Helmholtz.Interfaces.RayForms.Disk (Estimate lemma_5_5_disk_at_collar)
open scoped Real ContDiff
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {S U : Set Medium} {H : Radial.Profile} {l : ℕ} {β M : ℝ}

/-- The real disk convention is identical in 5.5 and 5.7. The raw
representative need not obey any pointwise boundary condition. -/
def RealDiskEstimate (S : Set Medium) (b : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ n ∈ S, ∀ v : DiskContrast, ∀ f : Plane → ℝ,
    Measurable f → f =ᵐ[diskLebesgue] ⇑v →
    let w := diskOne.indicator f
    (∀ᵐ q ∂incomingMeasure b, IntegrableOn
      (fun t => w (actualFlow b n q t).1 / n.n (actualFlow b n q t).1)
        (Icc 0 (actualExit b n q))) ∧
    MemLp (rayIntegral n (actualFlow b) (actualExit b) w) 2 (incomingMeasure b) ∧
    negativeHalf (diskExtension v) ≤ C * raySize b n w

theorem RayEstimate.real_disk {b : ℝ} (h : RayEstimate b S) : RealDiskEstimate S b := by
  obtain ⟨C,hC,ha⟩ := h
  refine ⟨C,hC,?_⟩
  intro n hn v f hm he
  have hw : diskOne.indicator f =ᵐ[volume] ⇑(diskExtension v) := by
    refine Filter.EventuallyEq.trans ?_ (disk_extension_ae v).symm
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp he] with x hx
    by_cases h : x ∈ diskOne
    · simp only [indicator_of_mem h,hx h]
    simp only [indicator_of_notMem h]
  exact ha n hn _ (disk_extension_supported v) _ (hm.indicator measurableSet_ball) hw

theorem shared_collar (hs : SimpleFamily S) (hu : SimpleFamily U)
    (hne : S.Nonempty) (hue : U.Nonempty) :
    ∃ γ : ℝ, Collar hs γ ∧ Collar hu γ := by
  obtain ⟨r,d⟩ := collar_exists hs hne
  obtain ⟨t,e⟩ := collar_exists hu hue
  have hp := lt_min d.pos e.pos
  refine ⟨min r t,⟨hp,(min_le_left _ _).trans_lt d.small,?_⟩,
    ⟨hp,(min_le_right _ _).trans_lt e.small,?_⟩⟩
  · exact d.at_radius (by linarith) (by linarith [min_le_left r t])
  exact e.at_radius (by linarith) (by linarith [min_le_right r t])

def SharedSectionFive (S : Set Medium) (F : Forward) (l : ℕ) (β M : ℝ) :=
  ∃ (U : Set Medium) (B γ : ℝ) (hs : SimpleFamily S) (hu : SimpleFamily U)
      (d : Collar hs γ) (e : Collar hu γ) (q : Observation),
    1 ≤ B ∧ 0 < γ ∧ U ⊆ Diff.regular l β M ∧ SmoothBound U B ∧
    Approx S U ∧ Diff.UniformApproximation S U F F ∧
    ForwardProblem S F ∧ ForwardProblem U F ∧ reference d = reference e ∧
    CommonLens (reference d) S (1+4*γ) ∧
    PhysicalSynthesis (reference d) q S F ∧
    (∀ n ∈ S, ∀ m ∈ S, 2*π*(∫ x in ball (0:Plane) (1+γ),
      (Real.sqrt (n.n x)-Real.sqrt (m.n x))^2) ≤
      PhaseLift.energy (period (1+γ))
        (PhaseLift.tangent (timeGap (reference d) n m))) ∧
    CommonCircle e q F ∧ ClippingAt (reference e) U F ((l:ℝ)+β) ∧
    RealDiskEstimate S (1+γ) ∧ RealDiskEstimate U (1+γ) ∧
    Estimate (S ∪ U) (1+γ) ∧
    ∃ s : Survey, GeometricSurvey e s q F ((l:ℝ)+β) ∧
      ArcEstimate s U ∧ HilbertSchmidtEstimate s U

/-- The same 1+γ is valid for every original metric and every
approximant. Only the regularity required by the manuscript is used
for each lemma. In particular the constants in 5.5 precede the choice
of approximation index as well as the choice of medium. -/
theorem section_five_same_circle (o : CoreOptics) (src : OpticalSources)
    (hn : NormalVariationFormula) (c : ClassicalFacts H) (hj : BesselNormalization H)
    (h₂ : TwoOrders H) (hb : 0 < β) (hv : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β)
    (hM : 0 ≤ M) (hne : S.Nonempty) (hr : S ⊆ Diff.regular l β M)
    (hl : SimpleLimits S) {F : Forward} (f : ForwardProblem differentiableMedia F) :
    SharedSectionFive S F l β M := by
  have hs := family_of_limits hb hv hm hr hl
  obtain ⟨U,B,hB,hu,hr',hf,ha⟩ :=
    smooth_family_exact (simple_open o.peano) hs hb hv hM hm hr
  have hue : U.Nonempty := by
    obtain ⟨a,h⟩ := hne
    obtain ⟨u,he,_⟩ := ha a h
    exact ⟨u 0,he 0⟩
  obtain ⟨γ,d,e⟩ := shared_collar hs hu hne hue
  have fS := physical_restrict hv hm hr f
  have fU := physical_restrict hv hm hr' f
  have ht := data_limit c fS fU (geometry_simple o.expand hs)
    (geometry_simple o.expand hu) (dense_of_approx ha)
  obtain ⟨s,q,hg⟩ := e.lemmas_5_1_to_7 hue hf o (src.formulas c h₂)
    hn c hj h₂ fU hr' hb hv hm
  have hR : RayEstimate (1+γ) S :=
    lemma_5_5_at_collar o.peano src.sign src.polar src.santalo d hne
  have hV : RayEstimate (1+γ) U := by rw [← hg.radius]; exact hg.transform
  have hS := lemma_5_5_disk_at_collar o.peano src.sign src.polar src.santalo d hne
  have hU := lemma_5_5_disk_at_collar o.peano src.sign src.polar src.santalo e hue
  refine ⟨U,B,γ,hs,hu,d,e,canonicalObservationE c h₂ q,hB,d.pos,hr',hf,ha,ht,fS,fU,
    rfl,d.common_lens (s:=reference d) hne src.sign rfl rfl,
    lemma_5_1 c hj h₂ (reference d) fS (geometry_simple o.expand hs) q,
    ?_,hg.common,?_,hR.real_disk,hV.real_disk,hS.union hU,s,hg,hg.arcs.derivatives,
    lemma_5_7_hilbert_schmidt hg.valid⟩
  · exact fun _ h₁ _ h₂ => d.rigidity_area src.santalo h₁ h₂
  have hrad : (reference e).b = 1+γ := rfl
  simpa only [ClippingAt,timeGap,times,hg.radius,hrad] using hg.clipping

/-- The physical map may also be chosen before specifying a prior. -/
theorem section_five_all_families (o : CoreOptics) (src : OpticalSources)
    (hn : NormalVariationFormula) (c : ClassicalFacts H) (hj : BesselNormalization H)
    (h₂ : TwoOrders H) (d : FixedIncident) (ex : ExteriorExpansion) :
    ∃ F : Forward, ForwardProblem differentiableMedia F ∧
      ∀ (l : ℕ) (β M : ℝ), 0 < β → β ≤ 1 → 5 ≤ (l:ℝ)+β → 0 ≤ M →
      ∀ S : Set Medium, S.Nonempty → S ⊆ Diff.regular l β M → SimpleLimits S →
        SharedSectionFive S F l β M := by
  obtain ⟨F,f,_⟩ := one_map d ex c
  exact ⟨F,f,fun _ _ _ hb hv hm hM _ hne hr hl =>
    section_five_same_circle o src hn c hj h₂ hb hv hm hM hne hr hl f⟩

#print axioms RayEstimate.real_disk
#print axioms shared_collar
#print axioms section_five_same_circle
#print axioms section_five_all_families
end Helmholtz.Simple.Upper.Incoming.Boundary
end
