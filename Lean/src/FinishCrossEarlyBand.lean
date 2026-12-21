import FinishCrossEarlyRays
import FinishAContinuation
import FinishAData
import HourDPositive
import CnPhysicalRows
import CnGrafTheorem
import WFB3FinishCanonical

/-! main.tex 533–536 and 564–741. The prescribed data are L² classes.
The mean, the two Sobolev norms, and the logarithmic radius are those
of Theorem 1.1. No assumption of a continuous representative of the
given L² class is made. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Direct.Comparison Helmholtz.Direct.Interpolation
open Helmholtz.Paper.SmoothRows (cutResolvent)
open Helmholtz.WaveWindow.Control (Eligible CutTotal)
open Helmholtz.HourD Helmholtz.WFA2
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
open Helmholtz.Nontrapping.ShellGain.Arc (stencilLaw law_unit)
open Helmholtz.Nontrapping (mediumProfile negativeNorm)
open Helmholtz.Continuation (FourierBallBound halfBall bandMean)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Data (mismatch)
open Helmholtz2D.Radius (radius)
namespace Helmholtz.Main

variable {Y : Profile} {S : Set Data.Medium} {a b M K₀ α : ℝ}

namespace SectionTwo

/-- The comparison constant is chosen before either the medium or
the physical representative. The angular assertion includes k below
the measurement floor and real, possibly noninteger, decay orders. -/
theorem lemma_2_3_measured (c : ClassicalFacts Y) {k₀ : ℝ} (hk : 0 < k₀) :
    (∀ (T : Set Data.Medium) (F : Data.Forward), ForwardProblem T F →
      (∀ u ∈ T, ContDiff ℝ 1 u.n) → ∃ e, NearData T F e) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (T : Set Data.Medium) (F : Data.Forward) e,
      NearData T F e → WFA0.Comparison T F e k₀ C) ∧
    (∀ a b L : ℝ, 1 < a → a < b → 0 < L → ∃ C : ℝ, 0 < C ∧
      ∀ k : ℝ, 0 < k → ∀ z : Data.Plane, ‖z‖ ≤ 1 → ∀ j : ℤ, a*k < (j.natAbs:ℝ) →
      ‖normalized (kernelLine Y k b z) j‖ ≤ C * (k+j.natAbs:ℝ)^(-L)) := by
  obtain ⟨C,hC,ht⟩ := measured_comparison c.nicholson c.relations c.exterior circle_parseval hk
  refine ⟨fun _ _ hf hr => near_data c hf hr,⟨C,hC,?_⟩,(comparison c hk).2⟩
  rintro T F e ⟨W,u,hw,hu,he⟩ m hm n hn k hl
  have hp := hk.trans_le hl
  rw [hw.error hm hn hp,he m hm n hn k hp]
  exact ht k hl W _ _ _ _ (fun x hx => m.exterior x hx.le) (fun x hx => n.exterior x hx.le)
    (hu _ hm _ hp) (hu _ hn _ hp)

/-- Connect a pointwise incident wave acquired from the data to the
same cut synthesis operator as in Lemma 2.2. Uniqueness is applied
after Herglotz synthesis, hence no point masses occur in L²(S¹). -/
theorem observed_cut (c : ClassicalFacts Y) (ha : 0 < a)
    {D : Operators} {Z : Set Medium} {n : Medium} {k L : ℝ}
    (hD : PhysicalCuts D Z L) (hn : n ∈ Z) (hr : OriginalMedium n)
    (hl : ∀ x, a ≤ n x) (hk : 0 < k)
    {F : Direct.Acoustic.Forward} {U : TotalField} (hu : Physical F n k U) :
    CutTotal (D.V n k) U L := by
  have he : Eligible a n := ⟨hr.1,hl,fun x hx => hr.2.2 x (by linarith)⟩
  have hv := physical_rows c.nicholson c.relations c.lippmann c.green herglotz
    c.localSource hk hr hu
  intro g
  rw [← total_unique c.unique ha he hk (hD.total n hn k hk) hv g]
  exact hD.cut n hn k hk g

end SectionTwo

namespace SectionThree

/-- Both estimates concern the same measured mean, including the
endpoints of the frequency interval. -/
def MeasuredBand (S : Set Data.Medium) (α K₀ : ℝ) : Prop :=
  (∃ C₀ C c : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < c ∧
    ∀ F : Data.Forward, ForwardProblem S F → ∀ K : ℝ, K₀ ≤ K →
    ∀ n ∈ S, ∀ m ∈ S, FourierBallBound (halfBall (mediumProfile n m)) K
      (bandMean (mismatch F n m) (α*K) K) (negativeNorm (mediumProfile n m)) C₀ C c) ∧
  ∃ J C c c' : ℝ, 1 < J ∧ 0 < C ∧ 0 < c ∧ 0 < c' ∧
    ∀ F : Data.Forward, ForwardProblem S F → ∀ K : ℝ, K₀ ≤ K →
    ∀ n ∈ S, ∀ m ∈ S, ∀ δ : ℝ, 0 < δ →
      bandMean (mismatch F n m) (α*K) K ≤ δ → J*K ≤ radius K δ →
      halfBall (mediumProfile n m) (2*c*radius K δ) ≤ C*Real.exp (-c'*radius K δ)

theorem measured (h : Band (media S) α K₀) (hα : 0 < α) (hK₀ : 0 < K₀) :
    MeasuredBand S α K₀ := by
  obtain ⟨⟨C₀,C,c,h₀,hC,hc,hp⟩,⟨J,D,d,d',hJ,hD,hd,hd',hs⟩⟩ := h
  refine ⟨⟨C₀,C,c,h₀,hC,hc,?_⟩,J,D,d,d',hJ,hD,hd,hd',?_⟩
  · intro F hf K hK n hn m hm N hN
    obtain ⟨W,hW,hw⟩ := choose_data hf
    rw [HourD.ball_eq,negative_eq,mean_error hw hn hm hα (hK₀.trans_le hK)]
    have he := hp W hW K hK N hN n.n ⟨n,hn,rfl⟩ m.n ⟨m,hm,rfl⟩
    simpa only [neg_mul,penalty,Continuation.price] using he
  intro F hf K hK n hn m hm δ hδ he hQ
  obtain ⟨W,hW,hw⟩ := choose_data hf
  rw [mean_error hw hn hm hα (hK₀.trans_le hK)] at he
  rw [HourD.ball_eq]
  exact hs W hW K hK n.n ⟨n,hn,rfl⟩ m.n ⟨m,hm,rfl⟩ δ hδ he hQ

def OperatorApproximation (S : Set Data.Medium) (α K₀ D T : ℝ) (R : Operators) : Prop :=
    ∃ B d : ℝ, 0 < B ∧ 0 < d ∧
      ∀ K : ℝ, K₀ ≤ K → ∀ N : ℕ, 1 ≤ N → 16*K ≤ (N:ℝ) →
      ∀ k ∈ Icc (α*K) K, ∀ n ∈ S,
      ∀ (z : Direct.Comparison.Field) (V : ℂ → Direct.Comparison.Field),
        EntireFamily n.n z D T V →
      ∃ g : CircleL2, ‖g‖ ≤ B*Real.exp (B*penalty K N)*diskNorm 7 z ∧
        WeakTwo (17/16) (V k-(R.V n.n k g : Data.Plane → ℂ))
          (B*Real.exp (-d*(N:ℝ))*diskNorm 7 z)

/-- Lemma 3.2. Use the Herglotz equation already established for
the chosen R.U. No pointwise plane-wave family and no data map
are needed to produce the density. The same g controls both norms. -/
theorem operator_approximation (c : ClassicalFacts Y) {D T L : ℝ} {R : Operators}
    {G : Set Medium} (hcut : PhysicalCuts R G L)
    (hbound : ∀ k₀ : ℝ, 0 < k₀ → ∃ C : ℝ, 0 < C ∧ BoundedCuts R G L k₀ C)
    (hi : media S ⊆ G) (hL : 3/2 < L)
    (hα : 0 < α) (hu : α < 1) (hK₀ : 0 < K₀) (hD : 0 ≤ D)
    (hr : ∀ n ∈ S, ContDiff ℝ 1 n.n) (hb : ∀ n ∈ S, ∀ x, n.n x ≤ b) :
    OperatorApproximation S α K₀ D T R := by
  have hA : ∀ n ∈ media S, OriginalMedium n := by
    rintro _ ⟨n,hn,rfl⟩
    exact original (hr n hn)
  have hcontrast : ∀ n ∈ media S, ∀ x, |n x-1| ≤ |b|+1 := by
    rintro _ ⟨n,hn,rfl⟩ x
    exact abs_le.mpr ⟨by linarith [abs_nonneg b,n.pos x],
      by linarith [hb n hn x,le_abs_self b]⟩
  obtain ⟨C,hC,hb'⟩ := hbound _ (mul_pos hα hK₀)
  have hsmall (n) (hn : n ∈ media S) (k : ℝ) (hk : α*K₀ ≤ k) :
      cutResolvent (R.R n k) n k 1 (9/8) :=
    hb'.restriction n (hi hn) k hk 1 (9/8) (by linarith) (by linarith)
  have hnorm : ResolventBound (media S) R.R (α*K₀) C :=
    fun n hn => hb'.resolvent n (hi hn)
  obtain ⟨B,d,hB,hd,he⟩ := lemma_3_2 c.nicholson c.relations c.recurrence c.graf c.green
    herglotz c.poisson.continuous_data hα hu hK₀ (show 0 ≤ |b|+1 by positivity)
    hC.le hD hA hcontrast hsmall hnorm
  refine ⟨B,d,hB,hd,?_⟩
  intro K hK N hN hN' k hk n hn z V hv
  have hp := (mul_pos hα (hK₀.trans_le hK)).trans_le hk.1
  have hm : n.n ∈ media S := ⟨n,hn,rfl⟩
  obtain ⟨g,hg,ht⟩ := he K hK N hN hN' k hk n.n hm (R.U n.n k)
    (hcut.total n.n (hi hm) k hp) _ (disk_nonneg 7 z) (V k) (hv.slice hp)
  refine ⟨g,hg,ht.weak.change ?_⟩
  have ht' := hcut.cut n.n (hi hm) k hp
  filter_upwards [cut_agrees ht' (show 17/16 < L by linarith) g] with x hx hx'
  rw [Pi.sub_apply,Pi.sub_apply,hx hx'.le]

/-- Uniform order of choice for Lemmas 3.1 and 3.2. D and T work
simultaneously on the full closure before the choice of α and K₀.
Any subfamily can then be used as measurement domain. No continuation
of data from a subfamily to the closure is required. -/
def Joint (G : Set Medium) : Prop :=
  ∃ D T : ℝ, 0 < D ∧ 0 < T ∧ FullLift G D T ∧
    ∀ α K₀ : ℝ, 0 < α → α < 1 → 0 < K₀ →
      Approximation G α K₀ D T ∧ ∀ A ⊆ G, Band A α K₀

theorem joint_from_cuts (c : ClassicalFacts Y) (ha : 0 < a)
    {G Z : Set Medium} (hi : G ⊆ Z) (hA : ∀ n ∈ G, OriginalMedium n)
    (hb : ∀ n ∈ G, ∀ x, a ≤ n x ∧ n x ≤ b) (h : SectionTwo.AllCuts Z) : Joint G := by
  obtain ⟨R,_,hbound⟩ := h 8 (by norm_num)
  let B := |b|+1
  have hB : 0 ≤ B := by unfold B; positivity
  have hlo (n) (hn : n ∈ G) (x) := (hb n hn x).1
  have hhi (n) (hn : n ∈ G) (x) : n x ≤ B :=
    (hb n hn x).2.trans ((le_abs_self b).trans (by unfold B; linarith))
  have hcontrast (n) (hn : n ∈ G) (x) : |n x - 1| ≤ B := by
    apply abs_le.mpr
    unfold B
    constructor <;> linarith [(hb n hn x).1,(hb n hn x).2,abs_nonneg b,le_abs_self b]
  have hR (n) (hn : n ∈ G) (k : ℝ) (hk : 0 < k) :
      cutResolvent (R.R n k) n k 7 7 := by
    obtain ⟨_,_,ht⟩ := hbound k hk
    exact ht.restriction n (hi hn) k le_rfl 7 7 (by norm_num) (by norm_num)
  have hcut (A : Set Medium) (hsub : A ⊆ G) (r : ℝ) (hr : 0 < r) :
      ∃ M : ℝ, 0 ≤ M ∧ ResolventBound A R.R r M := by
    obtain ⟨M,hM,ht⟩ := hbound r hr
    exact ⟨M,hM.le,fun n hn => ht.resolvent n (hi (hsub hn))⟩
  obtain ⟨D,T,hD,hT,he,hfull⟩ := entire_from_tests c.poisson distribution_unique
    c.extension ha (show 0 < B by unfold B; positivity) hA hlo hhi hR (hcut G (Subset.refl _))
  refine ⟨D,T,hD,hT,hfull,?_⟩
  intro α K₀ hα hu hK₀
  constructor
  · obtain ⟨M,hM,hq⟩ := hcut G (Subset.refl _) _ (mul_pos hα hK₀)
    obtain ⟨L,w,hL,hw,ht⟩ := lemma_3_2_intrinsic c.nicholson c.relations c.recurrence
      c.graf c.green herglotz c.poisson.continuous_data c.lippmann c.localSource
      c.extension l1_plancherel plane_inversion hα hu hK₀ hB hM hD.le hA hcontrast hR hq
    refine ⟨L,w,hL,hw,?_⟩
    intro K hK N hN hN' k hk n hn F U hU z V hV
    have hs := hV.slice ((mul_pos hα (hK₀.trans_le hK)).trans_le hk.1)
    exact ht K hK N hN hN' k hk n hn F U hU _ (disk_nonneg 7 z) (V k) hs.1.weak hs.2
  intro A hsub
  have hA' (n) (hn : n ∈ A) := hA n (hsub hn)
  have hb' (n) (hn : n ∈ A) := hcontrast n (hsub hn)
  have hR' (n) (hn : n ∈ A) := hR n (hsub hn)
  have he' : SolvesEntire A D T := fun n hn => he n (hsub hn)
  constructor
  · exact proposition_3_3 c.nicholson c.relations c.recurrence c.graf c.green herglotz
      c.poisson c.lippmann c.localSource c.hankel c.exterior circle_parseval root_division
      disk_maximum c.continuity c.extension l1_plancherel plane_inversion plane_plancherel
      c.algebra hα hu hK₀ hB hA' hb' hR' (hcut A hsub) hD hT he'
  exact corollary_3_1 c.nicholson c.relations c.recurrence c.graf c.green herglotz
    c.poisson c.lippmann c.localSource c.hankel c.exterior circle_parseval root_division
    disk_maximum c.continuity c.extension l1_plancherel plane_inversion plane_plancherel
    c.algebra hα hu hK₀ hB hA' hb' hR' (hcut A hsub) hD hT he'

/-- A single physical family, with the actual stencil of §4. -/
theorem closure_to_data (o : CoreOptics) (c : ClassicalFacts Y) (hj : BesselNormalization Y)
    (ha : 0 < a) (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, C11 M u ∨ Sobolev (5/2) M u) (he : Escapes S) :
    (∃ H : ℝ, 0 < H ∧ SectionTwo.AllCuts (SectionTwo.enlarged (limits S a b) stencilLaw H)) ∧
    Joint (limits S a b) ∧
    ∀ α K₀ : ℝ, 0 < α → α < 1 → 0 < K₀ → MeasuredBand S α K₀ := by
  obtain ⟨hi,_,_,H,hH,hc⟩ := SectionTwo.lemma_2_2_family o c hj law_unit ha hb hM hp he
  have hA : ∀ m ∈ limits S a b, OriginalMedium m := by
    rintro m ⟨hd,hr,_,_,ht⟩
    exact ⟨hd,fun x => ha.trans_le (hr x).1,flat_limit ht⟩
  have hjoint := joint_from_cuts c ha
    (show limits S a b ⊆ SectionTwo.enlarged (limits S a b) stencilLaw H from
      fun _ h => Or.inl h) hA (b:=b) (fun _ h => h.2.1) hc
  refine ⟨⟨H,hH,hc⟩,hjoint,?_⟩
  obtain ⟨_,_,_,_,_,hw⟩ := hjoint
  intro α K₀ hα hu hK₀
  exact measured ((hw α K₀ hα hu hK₀).2 (media S) hi) hα hK₀

/-- Simultaneous operator and measurement formulation of §3. -/
theorem physical (o : CoreOptics) (c : ClassicalFacts Y) (hj : BesselNormalization Y)
    (ha : 0 < a) (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, C11 M u ∨ Sobolev (5/2) M u) (he : Escapes S) :
    ∃ (H : ℝ) (R : Operators) (D T : ℝ), 0 < H ∧ 0 < D ∧ 0 < T ∧
      PhysicalCuts R (SectionTwo.enlarged (limits S a b) stencilLaw H) 8 ∧
      (∀ k₀ : ℝ, 0 < k₀ → ∃ C : ℝ, 0 < C ∧
        BoundedCuts R (SectionTwo.enlarged (limits S a b) stencilLaw H) 8 k₀ C) ∧
      FullLift (limits S a b) D T ∧
      ∀ α K₀ : ℝ, 0 < α → α < 1 → 0 < K₀ →
        OperatorApproximation S α K₀ D T R ∧ MeasuredBand S α K₀ := by
  obtain ⟨⟨H,hH,hc⟩,⟨D,T,hD,hT,hfull,_⟩,hmeas⟩ := closure_to_data o c hj ha hb hM hp he
  obtain ⟨R,hR,hbound⟩ := hc 8 (by norm_num)
  have hi := (SectionTwo.lemma_2_1_family o ha hb hM hp).1
  refine ⟨H,R,D,T,hH,hD,hT,hR,hbound,hfull,?_⟩
  intro α K₀ hα hu hK₀
  exact ⟨operator_approximation (S:=S) (T:=T) (b:=b) c hR hbound (fun _ h => Or.inl (hi h)) (by norm_num)
    hα hu hK₀ hD.le (fun n hn => (hi (show n.n ∈ media S from ⟨n,hn,rfl⟩)).1)
    (fun n hn x => (hb n hn x).2),hmeas α K₀ hα hu hK₀⟩

/-- Proposition 3.3 and Corollary 3.1 specialized to a constructed
physical map. It is unique at every positive frequency on every
subfamily, even when another representative is supplied there. -/
def ObservedBand (S : Set Data.Medium) (F : Data.Forward) (α K₀ : ℝ) : Prop :=
  (∃ C₀ C c : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < c ∧
    ∀ K : ℝ, K₀ ≤ K → ∀ n ∈ S, ∀ m ∈ S,
    FourierBallBound (halfBall (mediumProfile n m)) K
      (bandMean (mismatch F n m) (α*K) K) (negativeNorm (mediumProfile n m)) C₀ C c) ∧
  ∃ J C c c' : ℝ, 1 < J ∧ 0 < C ∧ 0 < c ∧ 0 < c' ∧
    ∀ K : ℝ, K₀ ≤ K → ∀ n ∈ S, ∀ m ∈ S, ∀ δ : ℝ, 0 < δ →
      bandMean (mismatch F n m) (α*K) K ≤ δ → J*K ≤ radius K δ →
      halfBall (mediumProfile n m) (2*c*radius K δ) ≤ C*Real.exp (-c'*radius K δ)

open Helmholtz.Simple.Diff.Regularization (FixedIncident differentiableMedia Agrees one_map)
open Helmholtz.Instability.P1HS.Cone.Source (ExteriorExpansion)

theorem observed (o : CoreOptics) (c : ClassicalFacts Y) (hj : BesselNormalization Y)
    (d : FixedIncident) (ex : ExteriorExpansion)
    (ha : 0 < a) (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, C11 M u ∨ Sobolev (5/2) M u) (he : Escapes S) :
    ∃ F : Data.Forward, ForwardProblem S F ∧
      (∀ A ⊆ S, ∀ G : Data.Forward, ForwardProblem A G → Agrees A F G) ∧
      ∀ α K₀ : ℝ, 0 < α → α < 1 → 0 < K₀ → ObservedBand S F α K₀ := by
  obtain ⟨F,hF,hu⟩ := one_map d ex c
  obtain ⟨_,_,hr,_⟩ := SectionTwo.joint_modulus o hM hp
  have hi : S ⊆ differentiableMedia := fun _ hn => hr _ hn
  have hf : ForwardProblem S F := fun n hn => hF n (hi hn)
  refine ⟨F,hf,fun A hA => hu A (hA.trans hi),?_⟩
  have hband := (closure_to_data o c hj ha hb hM hp he).2.2
  intro α K₀ hα hupper hK₀
  obtain ⟨⟨C₀,C,c,h₀,hC,hc,hp'⟩,⟨J,D,r,r',hJ,hD,hr,hr',hs⟩⟩ :=
    hband α K₀ hα hupper hK₀
  exact ⟨⟨C₀,C,c,h₀,hC,hc,hp' F hf⟩,J,D,r,r',hJ,hD,hr,hr',hs F hf⟩

#print axioms observed
#print axioms SectionTwo.lemma_2_3_measured
#print axioms SectionTwo.observed_cut
#print axioms operator_approximation
#print axioms joint_from_cuts
#print axioms closure_to_data
#print axioms physical
#print axioms measured
end SectionThree
end Helmholtz.Main
end
