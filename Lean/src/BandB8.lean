import ReleaseB8

/-! §5. Choose the approximating sequence before the measurement band.
The same estimate covers original, smoothed and mixed pairs. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Regularization
open Set Filter MeasureTheory
open scoped Topology Real
open Helmholtz.Data Helmholtz.Acoustic Helmholtz.HourD
open Smoothing (Approx Close)

variable {S U : Set Medium} {F : Forward} {H : Radial.Profile}

def AllBands (S U : Set Medium) (F : Forward) : Prop :=
  ∃ u : S → ℕ → Medium,
    (∀ a : S, (∀ i, u a i ∈ U) ∧
      Tendsto (fun i => (u a i).l2) atTop (𝓝 a.val.l2) ∧
      Tendsto (fun i => (u a i).linf) atTop (𝓝 a.val.linf) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, Close 4 η (u a i).n a.val.n) ∧
    ∀ K : ℝ, 2 ≤ K → ∃ L : ℝ, 0 ≤ L ∧ ∀ a : S,
      ContinuousOn (F a.val) (Data.band K) ∧
      (∀ i, ContinuousOn (F (u a i)) (Data.band K)) ∧
      ∀ i, ∀ k ∈ Data.band K,
        ‖F (u a i) k - F a.val k‖ ≤ L * uniformError (u a i) a.val

theorem all_bands (c : ClassicalFacts H) (f : ForwardProblem S F)
    (g : ForwardProblem U F) (s : Geometry S) (t : Geometry U) (h : Approx S U) :
    AllBands S U F := by
  choose u hu h₂ h₀ hj using fun a : S => h a.val a.property
  refine ⟨u,fun a => ⟨hu a,h₂ a,h₀ a,hj a⟩,?_⟩
  intro K hK
  obtain ⟨L,hL,hl⟩ := total_bound c t hK
  obtain ⟨D,hD,hd⟩ := total_bound c s hK
  have hk : Data.band K ⊆ Ioi 0 := by
    intro k hb
    change 0 < k
    linarith [show K/2 ≤ k from hb.1]
  refine ⟨bandCost K L D,by unfold bandCost; positivity,?_⟩
  intro a
  exact ⟨(forward_continuous c f a.property (hd _ a.property).1).mono hk,
    fun i => (forward_continuous c g (hu a i) (hl _ (hu a i)).1).mono hk,
    fun i _ hb => compare_patterns c g f hK hl hd hL hD (hu a i) a.property hb⟩

theorem AllBands.mixed (h : AllBands S U F) (c : ClassicalFacts H)
    (g : ForwardProblem U F) (t : Geometry U) :
    UniformApproximation (S ∪ U) U F F := by
  obtain ⟨u,hu,hK⟩ := h
  intro K hk a ha
  rcases ha with h | h
  · let x : S := ⟨a,h⟩
    obtain ⟨L,_,hp⟩ := hK K hk
    obtain ⟨hi,h₂,h₀,_⟩ := hu x
    obtain ⟨hf,hg,he⟩ := hp x
    refine ⟨u x,fun i => L * uniformError (u x i) x.val,hi,h₂,h₀,hf,hg,?_,he⟩
    simpa only [uniformError,sub_self,norm_zero,mul_zero] using
      ((h₀.sub_const x.val.linf).norm.const_mul L)
  obtain ⟨D,_,hd⟩ := total_bound c t hk
  have hb : Data.band K ⊆ Ioi 0 := by
    intro k hh
    change 0 < k
    linarith [show K/2 ≤ k from hh.1]
  have hc := (forward_continuous c g h (hd _ h).1).mono hb
  exact ⟨fun _ => a,fun _ => 0,fun _ => h,tendsto_const_nhds,tendsto_const_nhds,
    hc,fun _ => hc,tendsto_const_nhds,by simp⟩
end Helmholtz.Simple.Diff.Regularization
end

noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open MeasureTheory Set Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Diff.Smoothing
open Helmholtz.Simple.Upper.Uniform (RealCoefficients ActualRemainder)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.Paper.Window (HankelProfile)
open Helmholtz.Simple.OpticalComparison (period)
open scoped Real ContDiff
open Helmholtz.Simple.Upper.Uniform (ArcEstimate HilbertSchmidtEstimate lemma_5_7_hilbert_schmidt)
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096

open Helmholtz.Simple.Diff.Regularization
open Helmholtz.HourD (CoreOptics geometry_simple)
open Helmholtz.Nontrapping.ShellGain.Arc.Flat (MultiplicativeTrace disk_facts)



def MixedApproximation {H : Radial.Profile} (F : Forward) (c : ClassicalFacts H)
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
        AllBands S U F ∧ Diff.UpperRates (S ∪ U) F ((l:ℝ)+β)

theorem FullApproximation.mixed {H : Radial.Profile} {F : Forward}
    {c : ClassicalFacts H} {a : ∃ V, HankelProfile 1 (H 0) V}
    (h : FullApproximation F c a) (f : Acoustic.ForwardProblem differentiableMedia F)
    (o : CoreOptics) (expvol : ExpB8.ExponentialVolume)
    (fixedJacobi : VariationB8.FixedTimeJacobi)
    (direct : SantaloB8.DirectSantalo) (trace : MultiplicativeTrace) :
    MixedApproximation F c a := by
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
  exact simple_upper_limit hb hv hM hm hu o c
    (Helmholtz.Instability.P1HS.Cone.Source.BesselFlux.normalization c) h₂ fo hF hn
    (fun ne => d.b8_measured ne hb hv hm hu hsmooth o fo)
    (bands.mixed c hF (geometry_simple o.expand hU))

theorem MixedApproximation.upper {H : Radial.Profile} {F : Forward}
    {c : ClassicalFacts H} {a : ∃ V, HankelProfile 1 (H 0) V}
    (h : MixedApproximation F c a)
    (unique : ∀ T ⊆ differentiableMedia, ∀ G : Forward, Acoustic.ForwardProblem T G → Agrees T F G)
    (l : ℕ) (β : ℝ) (hb : 0 < β) (hv : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β)
    (S : Set Medium) (M : ℝ) (hM : 0 ≤ M) (hS : S ⊆ Diff.regular l β M) (hs : SimpleLimits S) :
    Diff.UpperRates S F ((l:ℝ)+β) ∧
    (∀ K : ℝ, 2 ≤ K → ∀ x ∈ S, ∀ y ∈ S, onMean F K 0 x y → x = y) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ G : Forward, Acoustic.ForwardProblem S G →
      BothCosts S G ((l:ℝ)+β) C := by
  have rates : Diff.UpperRates S F ((l:ℝ)+β) := by
    by_cases ne : S.Nonempty
    · obtain ⟨U,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,C,hC,est⟩ :=
        h S l β M ne (family_of_limits hb hv hm hS hs) hb hv hM hm hS
      exact ⟨C,hC,fun K hk x hx y hy => est K hk x (Or.inl hx) y (Or.inl hy)⟩
    exact ⟨1,zero_lt_one,fun _ _ x hx => (ne ⟨x,hx⟩).elim⟩
  refine ⟨rates,fun _ hk _ hx _ hy => rates.unique_mean hm hk hx hy,?_⟩
  obtain ⟨C,hC,est⟩ := rates
  have hl : 1 ≤ l := by exact_mod_cast (by linarith : (1:ℝ) ≤ (l:ℝ))
  exact ⟨C,hC,fun G g => (unique S (regular_inclusion hl hS) G g).transfer_cost est⟩

#print axioms FullApproximation.mixed
#print axioms MixedApproximation.upper
end Helmholtz.Simple.Upper.Incoming.Boundary
end

