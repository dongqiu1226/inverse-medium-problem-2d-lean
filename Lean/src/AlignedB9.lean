import BandB8

noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Diff.Smoothing
open Helmholtz.Simple.Diff.Regularization
open Helmholtz.HourD (CoreOptics ClassicalFacts geometry_simple)
set_option maxHeartbeats 5300000
set_option synthInstance.maxSize 4096

open HalfOrder.Variation (AxisJets frames_of_axis)
open Helmholtz.Simple.Upper.Defect.Cone (emitted standard)
open Helmholtz.Simple.PhaseLift

/-- The disk used for the inverse estimate can be chosen to give
exactly the corrected signal and the normal response of the survey.
The patch width and numerical bound are auxiliary fields only. -/
theorem GeometricSurvey.matched_upper {H : Radial.Profile} {F : Forward}
    {U : Set Medium} {A γ β M : ℝ} {l : ℕ} {hU : SimpleFamily U}
    {d : Collar hU γ} {s : Survey} {q : Observation}
    (h : GeometricSurvey d s q F ((l:ℝ)+β))
    (ne : U.Nonempty) (hb : 0 < β) (hv : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β)
    (hu : U ⊆ Diff.regular l β M) (hf : SmoothBound U A)
    (o : CoreOptics) (fo : OpticalFormulas H) (hn : NormalVariationFormula)
    (cH : ClassicalFacts H) (h₂ : Helmholtz.Paper.WKB.TwoOrders H)
    {S : Set Medium} (hM : 0 ≤ M) (f : Acoustic.ForwardProblem U F) (bands : AllBands S U F) :
    ∃ p : DiskData U ((l:ℝ)+β), p.s.model = s.model ∧ p.s.b = s.b ∧
      p.s.D = s.D ∧ p.s.j = s.j ∧ p.s.correct = s.correct ∧ p.s.cosine = s.cosine ∧
      p.s.endpoint = s.endpoint ∧ p.s.entry = s.entry ∧ p.s.center = s.center ∧
      p.s.signal = s.signal ∧ p.s.response = s.response ∧
      Diff.UpperRates (S ∪ U) F ((l:ℝ)+β) := by
  have hop := simple_open o.peano
  have jets := d.jets ne
  have launch := d.launch hop fo.santalo
  have polar := d.polar fo.sign jets
  have bounds := Uniform.reference_bounds d ne hf
  obtain ⟨obs,ht,hreg,htop⟩ := Uniform.reference_times d ne hf hu hb hv hm
  obtain ⟨c,L,hc,_,⟨waves⟩⟩ := JetBounds.choose bounds ne polar hn fo.polar fo.santalo launch
  let t := instrument γ c L d.pos hc
  have hp : Physical t (1+3*γ) := survey_physical γ c L 1 d.pos hc one_pos (emitted (1+γ) γ)
  have ax : AxisJets t U := Uniform.axis_four hU ne polar.simple hf
    (zero_lt_one.trans (t.hd.trans t.hb)) t.hb hp.radius
  have frames := frames_of_axis hop polar ne hp.toAligned ax
  let p : DiskData U ((l:ℝ)+β) :=
    ⟨hU,t,standard d (s:=t) rfl,obs,1+3*γ,hp.toAligned,polar.simple,jets,launch,
      hp.times polar.simple ne obs ht hreg htop,frames,waves⟩
  have model : t.model = s.model := h.model.symm
  have radius : t.b = s.b := h.radius.symm
  have interior : t.D = s.D := h.interior.symm
  refine ⟨p,model,radius,interior,h.jacobi.symm,h.correction.symm,h.cosine.symm,
    h.endpoint.symm,h.entry.symm,h.center.symm,?_,?_,?_⟩
  · change t.signal = s.signal
    funext x y k
    simp only [Survey.signal,model,radius,interior]
  · change t.response = s.response
    funext x y g
    simp only [Survey.response,model]
  have upperU := Diff.Launched.measured_upper hb hv hM hm hu o.expand cH
    (Helmholtz.Instability.P1HS.Cone.Source.BesselFlux.normalization cH) h₂ f
    (p.measured ne fo cH)
  exact upperU.of_approximation hm (bands.mixed cH f (geometry_simple o.expand hU)).band


open MeasureTheory Metric
open Helmholtz.Simple.Upper.Uniform (RealCoefficients ActualRemainder ArcEstimate HilbertSchmidtEstimate)
open Helmholtz.Paper.Window (HankelProfile)
open Helmholtz.Simple.OpticalComparison (period)
open scoped Real ContDiff
open Helmholtz.Nontrapping.ShellGain.Arc.Flat (MultiplicativeTrace disk_facts)

def AlignedApproximation {H : Radial.Profile} (F : Forward) (c : ClassicalFacts H)
    (a : ∃ V, HankelProfile 1 (H 0) V) : Prop :=
  ∀ (S : Set Medium) (l : ℕ) (β M : ℝ), S.Nonempty → SimpleFamily S →
    0 < β → β ≤ 1 → 0 ≤ M → 5 ≤ (l:ℝ)+β → S ⊆ Diff.regular l β M →
    ∃ (U : Set Medium) (A : ℝ) (hU : SimpleFamily U) (γ : ℝ) (d : Collar hU γ),
      1 ≤ A ∧ U ⊆ Diff.regular l β M ∧ SmoothBound U A ∧ Approx S U ∧
      Acoustic.ForwardProblem U F ∧ RealCoefficients d ∧
      ∃ (s : Survey) (o : Observation) (C B : ℝ),
        o.green = chosenGreenE c (Helmholtz.Main.HankelJets.two_orders c.relations
          c.hankel (Classical.choose_spec a)) ∧ 0 < C ∧ 0 < B ∧
        (∀ n ∈ U, ∀ k : ℝ, 1 ≤ k → ActualRemainder d o C B n k) ∧
        (∀ n ∈ U, ∀ m ∈ U,
          2*π*(∫ x in ball (0:Plane) (reference d).b, (Real.sqrt (n.n x)-Real.sqrt (m.n x))^2) ≤
          PhaseLift.energy (period (reference d).b) (PhaseLift.tangent (timeGap (reference d) n m))) ∧
        GeometricSurvey d s o F ((l:ℝ)+β) ∧ NativeClippingAt (reference d) U F ((l:ℝ)+β) ∧
        ArcEstimate s U ∧ HilbertSchmidtEstimate s U ∧
        AllBands S U F ∧
        ∃ p : DiskData U ((l:ℝ)+β), p.s.model = s.model ∧ p.s.b = s.b ∧
          p.s.D = s.D ∧ p.s.j = s.j ∧ p.s.correct = s.correct ∧ p.s.cosine = s.cosine ∧
          p.s.endpoint = s.endpoint ∧ p.s.entry = s.entry ∧ p.s.center = s.center ∧
          p.s.signal = s.signal ∧ p.s.response = s.response ∧
          Diff.UpperRates (S ∪ U) F ((l:ℝ)+β)

theorem FullApproximation.aligned {H : Radial.Profile} {F : Forward}
    {c : ClassicalFacts H} {a : ∃ V, HankelProfile 1 (H 0) V}
    (h : FullApproximation F c a) (f : Acoustic.ForwardProblem differentiableMedia F)
    (o : CoreOptics) (expvol : ExpB8.ExponentialVolume)
    (fixedJacobi : VariationB8.FixedTimeJacobi)
    (direct : SantaloB8.DirectSantalo) (trace : MultiplicativeTrace) :
    AlignedApproximation F c a := by
  intro S l β M hne hs hb hv hM hm hr
  obtain ⟨U,A,hU,γ,d,hA,hu,hsmooth,happrox,hF,hcoeff,s,q,C,B,
    hgreen,hC,hB,hrem,hrigid,hgeo,hclip,harc,hhs⟩ := h S l β M hne hs hb hv hM hm hr
  have bands := all_bands c (physical_restrict hv hm hr f) hF
    (geometry_simple o.expand hs) (geometry_simple o.expand hU) happrox
  refine ⟨U,A,hU,γ,d,hA,hu,hsmooth,happrox,hF,hcoeff,s,q,C,B,
    hgreen,hC,hB,hrem,hrigid,hgeo,hclip,harc,hhs,bands,?_⟩
  have hj := jacobi_sign_of_criterion (ExpB8.criterion expvol)
  have hw := PolarB8.from_local_jacobian (ExpB8.local_jacobian expvol) hj
  have hl := MeasureB8.santalo_identity (SantaloB8.recover_chart direct)
  have hn := VariationB8.normal_variation fixedJacobi
  have h₂ := Helmholtz.Main.HankelJets.two_orders c.relations c.hankel (Classical.choose_spec a)
  let fo : OpticalFormulas H :=
    ⟨⟨hgeo.valid.fresnel,Defect.Shell.symbol_of_two_orders_b8 c.relations h₂,
      disk_facts c.poisson trace⟩,hj,hw,hl⟩
  have ne : U.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨u,hi,_⟩ := happrox x hx
    exact ⟨u 0,hi 0⟩
  exact hgeo.matched_upper ne hb hv hm hu hsmooth o fo hn c h₂ hM hF bands

theorem AlignedApproximation.mixed {H : Radial.Profile} {F : Forward}
    {c : ClassicalFacts H} {a : ∃ V, HankelProfile 1 (H 0) V}
    (h : AlignedApproximation F c a) : MixedApproximation F c a := by
  intro S l β M hne hs hb hv hM hm hr
  obtain ⟨U,A,hU,γ,d,hA,hu,hsmooth,happrox,hF,hcoeff,s,q,C,B,
    hgreen,hC,hB,hrem,hrigid,hgeo,hclip,harc,hhs,bands,
    _p,_model,_radius,_interior,_jacobi,_correction,_cosine,_endpoint,_entry,_center,
    _signal,_response,upper⟩ := h S l β M hne hs hb hv hM hm hr
  exact ⟨U,A,hU,γ,d,hA,hu,hsmooth,happrox,hF,hcoeff,s,q,C,B,
    hgreen,hC,hB,hrem,hrigid,hgeo,hclip,harc,hhs,bands,upper⟩

#print axioms FullApproximation.aligned
#print axioms AlignedApproximation.mixed

#print axioms GeometricSurvey.matched_upper
end Helmholtz.Simple.Upper.Incoming.Boundary
end

