# Main proofs in Lean

These four modules reproduce the source in [LeanSource.zip](LeanSource.zip). The imported lemmas and definitions are in the archive. For full declaration types, including the hypotheses introduced by section variables, see [Verification.md](Verification.md).

## Theorem 1.1

src/Standalone21.lean

```lean
import Map21
import CommonScale21
import LimitRays21
import RawModuli

/-! Theorem 1.1 and Proposition 4.1 with the inputs of Sections 2–4 alone.
Choose the frequency independently of the two physical representatives. -/
noncomputable section
open Set Filter MeasureTheory
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.StaticConstruction.Standard
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Nontrapping.PhysicalPrior
open Helmholtz.Nontrapping.ShellGain.Elliptic
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Paper.Window (HankelProfile)

open Helmholtz.Simple.Diff.Regularization
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Concentration.Shortening.Rounding.Trace (contrast lifted powerEnergy)
open Helmholtz.Concentration.Shortening.Rounding.Evolution (SurfaceTheorem SignedCollar)
open Helmholtz.Nontrapping.ShellGain.Annulus (Annular general)
open Helmholtz.Concentration.Shortening.Rounding.Trace (SmoothComposition)
open scoped ContDiff Topology
namespace Helmholtz.Main
set_option maxHeartbeats 4000000


open SectionThree (reading_unique)
open Helmholtz.Concentration.Virial (convergesC1)
open Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
open Evaluation.DiskScale (LaplaceInterior LocalEmbedding physical_interior)
open Helmholtz.Nontrapping.ShellGain.Measured (PaperAt common_observation)



open Helmholtz.Simple.Diff.LowerAudit.Coefficients (distance distance_two distance_top)
open Helmholtz.Nontrapping (penalty)
open Helmholtz2D.Radius (radius)
open scoped ENNReal

def CommonMaximum (F : Forward) :=
  ∀ m ∈ differentiableMedia, ∀ n ∈ differentiableMedia,
  ∀ I : Set ℝ, IsCompact I → I.Nonempty → I ⊆ Ioi 0 →
    ∃ t ∈ I, ∀ G H : Forward, ForwardProblem {m} G → ForwardProblem {n} H →
      observedError G H m n t = mismatch F m n t ∧
      IsGreatest (observedError G H m n '' I) (mismatch F m n t) ∧
      maximum (observedError G H m n) I = mismatch F m n t

theorem common_maximum {F : Forward} {Y : Radial.Profile}
    (c : ClassicalFacts Y) (hf : ForwardProblem differentiableMedia F) :
    CommonMaximum F := by
  intro m hm n hn I hc hi hp
  have cont : ContinuousOn (mismatch F m n) I :=
    ((forward_continuous c hf hm hm).sub (forward_continuous c hf hn hn)).norm.mono hp
  obtain ⟨t,ht,top⟩ := hc.exists_isMaxOn hi cont
  refine ⟨t,ht,?_⟩
  intro G H g h
  have same (k : ℝ) (hk : k ∈ I) : observedError G H m n k = mismatch F m n k := by
    rw [observedError,mismatch,reading_unique c hf hm hm g k (hp hk),
      reading_unique c hf hn hn h k (hp hk)]
  have greatest : IsGreatest (observedError G H m n '' I) (mismatch F m n t) := by
    refine ⟨⟨t,ht,same t ht⟩,?_⟩
    rintro _ ⟨k,hk,rfl⟩
    exact (same k hk).trans_le (top hk)
  exact ⟨same t ht,greatest,greatest.csSup_eq⟩

def PointwiseRates (S : Set Medium) (s r q : ℝ) :=
  (∀ k K₀ : ℝ, 0 < k → k < K₀ →
    ∃ C > (0:ℝ), ∀ m ∈ S, ∀ n ∈ S, ∀ G H : Forward,
    ForwardProblem {m} G → ForwardProblem {n} H →
    ∀ K δ : ℝ, K₀ ≤ K → 0 < δ → (∀ t ∈ Icc k K, observedError G H m n t ≤ δ) →
      distance 2 m.n n.n ≤ C * (δ + radius K δ ^ (-s)) ∧
      distance ∞ m.n n.n ≤ C * (δ ^ r + radius K δ ^ (-q))) ∧
  (∀ k K₀ α : ℝ, 0 < k → k < K₀ → 0 < α → α < 1 →
    ∃ σ C : ℝ, 0 < σ ∧ 0 < C ∧ ∀ m ∈ S, ∀ n ∈ S, ∀ G H : Forward,
    ForwardProblem {m} G → ForwardProblem {n} H →
    ∀ K κ δ : ℝ, K₀ ≤ K → k ≤ κ → κ ≤ α*K → 0 < δ →
      (∀ t ∈ Icc κ K, observedError G H m n t ≤ δ) →
      distance 2 m.n n.n ≤ C * (penalty σ κ k δ + radius K δ ^ (-s)) ∧
      distance ∞ m.n n.n ≤ C * (penalty σ κ k δ ^ r + radius K δ ^ (-q)))

theorem UniformRates.pointwise {S : Set Medium} {s r q : ℝ} (h : UniformRates S s r q) :
    PointwiseRates S s r q := by
  constructor
  · intro k K₀ hk hk₀
    obtain ⟨C,hC,bound⟩ := h.fixed k K₀ hk hk₀
    refine ⟨C,hC,?_⟩
    intro m hm n hn G H g f K δ hK hδ hmeas
    rw [distance_two,distance_top]
    apply bound m hm n hn G H g f K δ hK hδ
    apply csSup_le ((nonempty_Icc.mpr (hk₀.le.trans hK)).image _)
    rintro _ ⟨t,ht,rfl⟩
    exact hmeas t ht
  intro k K₀ α hk hk₀ ha hb
  obtain ⟨σ,C,hσ,hC,bound⟩ := h.moving k K₀ α hk hk₀ ha hb
  refine ⟨σ,C,hσ,hC,?_⟩
  intro m hm n hn G H g f K κ δ hK hlo hhi hδ hmeas
  rw [distance_two,distance_top]
  apply bound m hm n hn G H g f K κ δ hK hlo hhi hδ
  have edge := hhi.trans (mul_lt_of_lt_one_left ((hk.trans hk₀).trans_le hK) hb).le
  apply csSup_le ((nonempty_Icc.mpr edge).image _)
  rintro _ ⟨t,ht,rfl⟩
  exact hmeas t ht

theorem theorem_1_1_direct {Y : Radial.Profile} {R : Quantizer}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts Y) {r j : ℕ} (hG : SimpleGreen)
    (hR : WeakFourier R r) (ht : BinaryTaylor R j) (g : TestGarding)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP Y) (spec : PositiveSpectralTheorem)
    (hankel : ∃ V, HankelProfile 1 (Y 0) V) (poisson : B8.PoissonRegularity)
    (H : LaplaceInterior) (L : LocalEmbedding) :
    ∃ (F : Forward) (Q : Quantizer), ForwardProblem differentiableMedia F ∧
      Fixed.Left Q ∧ WeakFourier Q r ∧ CommonMaximum F ∧ MeasuredFamilies Y F Q ∧
      IncreasingStability F ∧ PhysicalStability ∧ Block41.Proposition41 ∧
      (∀ S : Set Medium,
        (FamilyHypotheses S FullC11 → PointwiseRates S 2 (4/5) 2) ∧
        (FamilyHypotheses S PlaneH52 → PointwiseRates S (5/2) (3/4) (3/2))) ∧
      ∀ (A : Set Medium) (l u M : ℝ), 0 < l →
        (∀ n ∈ A, ∀ x, l ≤ n.n x ∧ n.n x ≤ u) →
        (∀ m ∈ limits A l u, Helmholtz.Concentration.Shortening.Rounding.Coarse.Nontrapping m) →
        0 ≤ M → ((∀ n ∈ A, RealC11 M n) ∨ (∀ n ∈ A, PlaneH52 M n)) →
        Arc.JointLimits A (limits A l u) Arc.stencilLaw ∧ Evaluation.CommonScale A Arc.stencilLaw Q := by
  obtain ⟨F,hF,_⟩ := one_map (B8.fixed_from_poisson c poisson)
    (Helmholtz.Instability.P1HS.Cone.Source.exterior_proved c) c
  obtain ⟨Q,lq,left,hQ⟩ := realize_left hR
  have rules := physical_rules hG.scalar lq left hQ (hQ.transfer hR ht) (g.positive left)
  have joint := measured_families shortening tube composition c left rules speed lap spec hankel H L hF
  obtain ⟨stable,block⟩ := joint.all.stability
  refine ⟨F,Q,hF,left,hQ,common_maximum c hF,joint,joint.increasing,stable,block,?_,?_⟩
  · exact fun S => ⟨fun h => ((stable S).1 h).pointwise,fun h => ((stable S).2 h).pointwise⟩
  intro A l u M hl hu hn hM hp
  have hh := (joint A l u M hl hu hn hM hp).2 ∅ isCompact_empty (by simp)
  exact ⟨hh.limit_rays,hh.common_scale left⟩

#print axioms theorem_1_1_direct
#check theorem_1_1_direct
end Helmholtz.Main
end
```

## Theorem 1.2

src/WFB3FinishMain.lean

```lean
import FinishB2Travel
import WFB3FinishGeometry
import FinishStatements

/-! main.tex, lines 225–284. The two upper bounds apply to the original
prior. The sharpness statements are simultaneous on every sufficiently
small ball. The threshold is chosen independently of the forward map,
the polynomial and exponential cutoffs and all observation frequencies. -/
noncomputable section
namespace Helmholtz.Main
open Set
open Helmholtz.Data Helmholtz.HourD Helmholtz.Interfaces
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.P1S5Flow (smallClass)
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.Instability.P1HS.Cone.Source (ExteriorExpansion)
open Helmholtz.Concentration.BTwo.Ge.BVP (SmoothInitialValue PathOmega smooth_contraction)
open Helmholtz.Simple.Diff
open Helmholtz.Simple.Diff.Regularization (FixedIncident differentiableMedia Agrees
  family_of_limits physical_restrict regular_inclusion)
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 2048

variable {H : Radial.Profile}
  (o : CoreOptics) (c : ClassicalFacts H) (hj : BesselNormalization H)
  (h₂ : TwoOrders H) (fo : OpticalFormulas H) (hn : NormalVariationFormula)

include o c hj h₂ fo hn

theorem upper_simple_class {l : ℕ} {β M : ℝ} {S : Set Medium} {F : Forward}
    (d : FixedIncident) (ex : ExteriorExpansion)
    (hb : 0 < β) (hv : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β) (hM : 0 ≤ M)
    (hS : S ⊆ regular l β M) (hs : SimpleFamily S) (hF : ForwardProblem S F) :
    UpperRates S F ((l:ℝ)+β) :=
  Regularization.upper hb hv hM hm hS hs o c hj h₂ fo hn hF d ex
    (Smoothing.simple_open o.peano) (measured_geometry hb hv hm o fo)

theorem sharp_simple_class (ho : PathOmega)
    (hiv : SmoothInitialValue) :
    ∃ η : ℝ, 0 < η ∧ ∀ (l : ℕ) (β ε : ℝ),
      0 < β → β ≤ 1 → 5 ≤ (l:ℝ)+β → 0 < ε → ε ≤ η →
      SimpleFamily (smallClass l β ε) ∧
      ∀ G : Forward, ForwardProblem (smallClass l β ε) G →
        UpperRates (smallClass l β ε) G ((l:ℝ)+β) ∧
        SharpRates (smallClass l β ε) G ((l:ℝ)+β) := by
  obtain ⟨η,hη,_,h⟩ := Smoothing.small_simple o.peano
  refine ⟨η,hη,?_⟩
  intro l β ε hb hv hm he hε
  have hs := h l β ε hb hv hm he.le hε
  refine ⟨hs,?_⟩
  intro G hG
  exact Regularization.small_rates hb hv he hm hs o c hj h₂ fo hn hG ho smooth_contraction hiv
    (measured_geometry hb hv hm o fo)

theorem theorem_1_2 (d : FixedIncident) (ex : ExteriorExpansion)
    (ho : PathOmega) (hiv : SmoothInitialValue)
    {l : ℕ} {β : ℝ} (hb : 0 < β) (hv : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β) :
    (∀ (M : ℝ) (S : Set Medium) (F : Forward), 0 ≤ M → S ⊆ regular l β M →
      SimpleFamily S → ForwardProblem S F → UpperRates S F ((l:ℝ)+β)) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε ≤ η →
      SimpleFamily (smallClass l β ε) ∧
      ∀ G : Forward, ForwardProblem (smallClass l β ε) G →
        UpperRates (smallClass l β ε) G ((l:ℝ)+β) ∧
        SharpRates (smallClass l β ε) G ((l:ℝ)+β) := by
  constructor
  · intro M S F hM hS hs hF
    exact upper_simple_class o c hj h₂ fo hn d ex hb hv hm hM hS hs hF
  obtain ⟨η,hη,h⟩ := sharp_simple_class o c hj h₂ fo hn ho hiv
  exact ⟨η,hη,fun ε => h l β ε hb hv hm⟩

/-- The same upper constant works for every representative, and the
sharpness statements use the same measured map as the upper bound. -/
theorem simple_part (d : FixedIncident) (ex : ExteriorExpansion)
    (ho : PathOmega) (hiv : SmoothInitialValue)
    {F : Forward} (f : ForwardProblem differentiableMedia F)
    (uniq : ∀ S ⊆ differentiableMedia, ∀ G : Forward, ForwardProblem S G → Agrees S F G) :
    SimpleStability F := by
  intro l β hb hv hm
  have hl : 1 ≤ l := by exact_mod_cast (by linarith : (1:ℝ) ≤ (l:ℝ))
  obtain ⟨up,η,hη,sharp⟩ :=
    theorem_1_2 o c hj h₂ fo hn d ex ho hiv hb hv hm
  constructor
  · intro S M hM hS hlim
    have p := up M S F hM hS (family_of_limits hb hv hm hS hlim)
      (physical_restrict hv hm hS f)
    refine ⟨p,fun _ hk _ ha _ hb => p.unique_mean hm hk ha hb,?_⟩
    obtain ⟨C,hC,h⟩ := p
    exact ⟨C,hC,fun G g => (uniq S (regular_inclusion hl hS) G g).transfer_cost h⟩
  refine ⟨η,hη,?_⟩
  intro ε he hε
  obtain ⟨hs,h⟩ := sharp ε he hε
  have hS : smallClass l β ε ⊆ regular l β ε := small_regular
  obtain ⟨hu,hp⟩ := h F (physical_restrict hv hm hS f)
  exact ⟨hs.2,hu,hp,fun G g => (uniq _ (regular_inclusion hl hS) G g).transfer_sharp hp⟩

#print axioms simple_part
#print axioms upper_simple_class
#print axioms sharp_simple_class
#print axioms theorem_1_2
end Helmholtz.Main
end
```

## Theorem 1.3 and Corollary 1.1

src/WFC3FinishMain.lean

```lean
import WFC3FinishDetection
import NextD1Critical
import WFB3FinishForward
import FinishAAnalytical

/-! main.tex 300–348. The physical map can be specified in advance.
Alternatively choose it once on all smooth media, before prescribing
the size of the class, the rate exponents or any of the frequencies. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology ContDiff
namespace Helmholtz.Instability.P1HS.Cone
open P1Flow P1Flow.Emission P1Flow.Cutoff P1Flow.Model TestSpace Helmholtz.Data Strip
open Helmholtz.Critical Helmholtz.Critical.WFC0 Helmholtz.HourD
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Nontrapping.ShellGain.Elliptic
open Helmholtz.Instability.Patch.WFC1
open WFC1 WFC1.RigidStrip
open Helmholtz.StaticConstruction.Standard
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
  (FreeLAP PositiveSpectralTheorem)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal (FiniteSpeed)
open Helmholtz.Paper.Window (HankelProfile)
open Helmholtz.Simple.Diff.Regularization (smooth_map FixedIncident)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 2048

variable {A : Op ℂ LocalOp} {B : ℂ → ℂ} {lee : LeeFlow (Phase ℂ)}
    {e : OrthonormalBasis (Fin 2) ℝ ℂ} {P D : CompOp ℂ LocalOp}
    {H : Radial.Profile} {ν : Measure Triple} {U : SphereChart (Waves ν)}
    {Q : Quantizer}
    (w : WeylBounds e A P D) (pairing : UncutPairing A) (rules : ProductRules A P D)
    (hB : Hankel.Outgoing B) (c : ClassicalFacts H) (o : CoreOptics)
    (hj : BesselNormalization H) (ex : Source.ExteriorExpansion) (hs : Source.SameHankel B H)
    (ck : Source.CompactKernel) (gps : Source.PlaneEstimate)
    (pr₀ : LocalPrinciple A lee) (loc : Localization A) (ps : Pseudolocal A)
    (i : InteriorRegularity) (g : GreenTesting) (sr : OffWindow.StandardRules A)
    (law : Surface.AreaFormula ν) (spec : Surface.SpectralData U)
    (cal : Surface.StandardChart U)
    (left : Fixed.Left Q) (comp : Fixed.Composition Q) (func : Fixed.Functional Q)
    (tay : Fixed.ScalarTaylor) (lo : Fixed.Lower Q)
    (speed : FiniteSpeed) (lap : FreeLAP H) (spectral : PositiveSpectralTheorem)
    (hankel : ∃ F, HankelProfile 1 (H 0) F)

include w pairing rules hB c o hj ex hs ck gps pr₀ loc ps i g sr law spec cal
  left comp func tay lo speed lap spectral hankel

theorem theorem_1_3 {T : Forward} {ε : ℝ} (he : 0 < ε)
    (hT : Acoustic.ForwardProblem {n | small actual ε n} T) :
    Conclusion ε T ∧ Detection ε T ∧
      ∀ p θ : ℝ, 0 < p → 0 < θ → Corollary ε p θ T := by
  have analysis := Helmholtz.Main.analytical left comp func tay lo speed lap spectral hankel
  obtain ⟨h,cor⟩ := critical_measured he w pairing rules hB c o hj ex hs ck gps hT
    pr₀ loc ps i g sr law spec cal analysis
  exact ⟨h,h.detection c hT,cor⟩

theorem corollary_1_1 {T : Forward} {ε p θ : ℝ} (he : 0 < ε)
    (hT : Acoustic.ForwardProblem {n | small actual ε n} T) (hp : 0 < p) (ht : 0 < θ) :
    Corollary ε p θ T := by
  have h := theorem_1_3 w pairing rules hB c o hj ex hs ck gps pr₀ loc ps i g sr law
    spec cal left comp func tay lo speed lap spectral hankel he hT
  exact h.2.2 p θ hp ht

/-- One forward map for all the critical classes. -/
theorem critical_all_classes (d : FixedIncident) :
    ∃ T : Forward, Acoustic.ForwardProblem {n | ContDiff ℝ ∞ n.n} T ∧
    ∀ ε : ℝ, 0 < ε → Conclusion ε T ∧ Detection ε T ∧
      ∀ p θ : ℝ, 0 < p → 0 < θ → Corollary ε p θ T := by
  obtain ⟨T,hT⟩ := smooth_map (U:={n : Medium | ContDiff ℝ ∞ n.n}) d ex c
    (fun _ h => h)
  refine ⟨T,hT,?_⟩
  intro ε he
  exact theorem_1_3 w pairing rules hB c o hj ex hs ck gps pr₀ loc ps i g sr law
    spec cal left comp func tay lo speed lap spectral hankel he (fun n hn => hT n hn.1)

#print axioms theorem_1_3
#print axioms corollary_1_1
#print axioms critical_all_classes
end Helmholtz.Instability.P1HS.Cone
end
```

## Combined estimates

src/FullRates21.lean

```lean
import CompactResults21
import FlowDependence21
import CutFromAction
import UnmaskUnit
import JointPlane21
import Standalone21

/-! All observations use one physical forward map. Neither continuous
dependence of the rays nor a spectral cutoff error is supplied as data. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone
open Helmholtz.Instability.P1Flow P1Flow.Emission P1Flow.Cutoff P1Flow.Model TestSpace Strip
open Helmholtz.HourD
open Helmholtz.Instability.Patch.WFC1
open WFC1 WFC1.RigidStrip
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 2048


open Helmholtz.Data Helmholtz.Critical Helmholtz.Critical.WFC0
variable {A : Op ℂ LocalOp} {B : ℂ → ℂ} (lee : LeeFlow (Phase ℂ))
    {e : OrthonormalBasis (Fin 2) ℝ ℂ} {P D : CompOp ℂ LocalOp}
    {H : Radial.Profile} {ν : Measure Triple}

variable {T : Forward} {ε : ℝ}

open Helmholtz.StaticConstruction.Standard
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Nontrapping.PhysicalPrior
open Helmholtz.Nontrapping.ShellGain.Elliptic
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Paper.Window (HankelProfile)

open Helmholtz.Simple.Diff.Regularization
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Concentration.Shortening.Rounding.Trace (contrast lifted powerEnergy)
open Helmholtz.Concentration.Shortening.Rounding.Evolution (SurfaceTheorem SignedCollar)
open Helmholtz.Nontrapping.ShellGain.Annulus (Annular general)
open Helmholtz.Concentration.Shortening.Rounding.Trace (SmoothComposition)
open scoped ContDiff Topology
open Helmholtz.Main
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Nontrapping.ShellGain.Arc.Flat (MultiplicativeTrace)
open Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

open Helmholtz.Instability.Sphere
open WFC1.RigidStrip.Surface
open Helmholtz.Main.Evaluation.DiskScale (LaplaceInterior LocalEmbedding)
open WFC1.RigidStrip.Surface.DiskClass
include lee in
theorem full_rates_21 {R : Quantizer}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts H) {r j : ℕ}
    (hG : SimpleGreen)
    (hR : WeakFourier R r) (ht : BinaryTaylor R j) (g : TestGarding)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP H) (spec : PositiveSpectralTheorem)
    (hankel : ∃ V, HankelProfile 1 (H 0) V) (poisson : HourD.B8.PoissonRegularity)
    (w : WeylBounds e A P D) (weyl : SchwartzDisk.Realization A P D)

    (pde : PhysicalPropagation.PlaneTheory)
    (loc : Localization A)
    (ps : Pseudolocal A)
    (ordinary : OffWindow.OrdinaryLeft)
    (localLeft : OffWindow.LeftLocal A)
    (infty : OffWindow.InfinityPrinciple A)
    (support : OffWindow.WeylSupport A)
    (law : Surface.AreaFormula ν) (basis : Surface.HarmonicBasis ν)
    (interior : LaplaceInterior) (embedding : LocalEmbedding)
    (coherent : CoherentEvaluation A) (samples : SampleEstimate A)
    (exterior : ExteriorEstimate A)
    (compactProfile : ∀ {M : _root_.Helmholtz.Instability.P1Flow.Model ℂ}
      {U : Set ℂ} {a : ℝ} {f : ℂ → Triple} (p : Transfer ν M a U f),
      IsConformal f U → (∀ x ∈ phaseOpen M U, 0 < chartEnergy f x) →
      ∀ k : ℕ → ℝ, (∀ n, 1 ≤ k n) → StrictAnti (scale k) → Tendsto (scale k) atTop (𝓝 0) →
        CompactAction A p basis.chart k)
    (finiteComposition : ∀ {M : _root_.Helmholtz.Instability.P1Flow.Model ℂ}
      {U : Set ℂ} {a : ℝ} {f : ℂ → Triple} (p : Transfer ν M a U f),
      IsConformal f U → (∀ x ∈ phaseOpen M U, 0 < chartEnergy f x) →
      ∀ k : ℕ → ℝ, (∀ n, 1 ≤ k n) → StrictAnti (scale k) → Tendsto (scale k) atTop (𝓝 0) →
        OrdinaryComposition A p basis.chart k)
    (transport : ∀ {M : _root_.Helmholtz.Instability.P1Flow.Model ℂ}
      {U : Set ℂ} {a : ℝ} {f : ℂ → Triple} (p : Transfer ν M a U f),
      IsConformal f U → (∀ x ∈ phaseOpen M U, 0 < chartEnergy f x) →
      ∀ k : ℕ → ℝ, (∀ n, 1 ≤ k n) → StrictAnti (scale k) → Tendsto (scale k) atTop (𝓝 0) →
        CompactEgorov A p basis.chart k)
    (expvol : ExpB8.ExponentialVolume) (fixedJacobi : VariationB8.FixedTimeJacobi)
    (direct : SantaloB8.DirectSantalo) (trace : MultiplicativeTrace) :
    ∃ (F : Forward) (K : Helmholtz.Main.Angular.KernelFamily) (Q : Quantizer),
      Fixed.Left Q ∧ WeakFourier Q r ∧ MeasuredFamilies H F Q ∧
      Helmholtz.Acoustic.ForwardProblem differentiableMedia F ∧
      CommonMaximum F ∧ IncreasingStability F ∧ LimitRays ∧
      (∀ S : Set Medium,
        (FamilyHypotheses S FullC11 → PointwiseRates S 2 (4/5) 2) ∧
        (FamilyHypotheses S PlaneH52 → PointwiseRates S (5/2) (3/4) (3/2))) ∧
      UniformCalculus Q ∧ Helmholtz.Simple.Diff.LowerAudit.Coefficients.RawBounds ∧
      Helmholtz.Main.SamePeaks F K ∧ PhysicalStability ∧ Block41.Proposition41 ∧ Helmholtz.Main.Unified F K ∧
      PhysicalFive F c hankel ∧
      Helmholtz.Simple.Diff.LowerAudit.PhysicalSharp F ∧
      (∀ ε : ℝ, 0 < ε → Helmholtz.Critical.WFC0.B8Moving.SameDiagonal ε F) ∧
      (∀ ε : ℝ, 0 < ε → Helmholtz.Main.IndependentReadings ε F K) ∧
      (∀ ε p θ : ℝ, 0 < ε → 0 < p → 0 < θ → Helmholtz.Main.FixedReadings ε p θ F K) ∧
      (∀ S : Set Medium, Helmholtz.Interfaces.SimpleFamily S →
        ∀ ℓ, Block41.Cut ℓ → Block41.Uniform S ℓ) := by
  obtain ⟨F,K,Q,left,hQ,m,uniform,raw,peaks,stab,block,u,rest⟩ :=
    compact_results_21 lee shortening tube composition c hG hR ht g speed lap spec hankel
      poisson w weyl pde loc ps ordinary localLeft
      (DiskClass.unmask_unit w.sequences.2.2 loc ps (DiskClass.disk_front loc samples exterior))
      infty support law basis
      interior embedding coherent samples exterior smooth_dependence compactProfile
      (fun p hf hp k hk hs hz => residual_cut w.sequences.2.2
        (fun n => inv_pos.mpr (zero_lt_one.trans_le (hk n))) hz basis.spectral.resolution (compactProfile p hf hp k hk hs hz)
          (finiteComposition p hf hp k hk hs hz))
      finiteComposition transport expvol fixedJacobi direct trace
  have hF := u.sectionOne.results.physical
  refine ⟨F,K,Q,left,hQ,m,hF,common_maximum c hF,m.increasing,m.limit_rays,?_,
    uniform,raw,peaks,stab,block,u,rest⟩
  exact fun S => ⟨fun h => ((stab S).1 h).pointwise,fun h => ((stab S).2 h).pointwise⟩

#print axioms full_rates_21
#check full_rates_21
end Helmholtz.Instability.P1HS.Cone
end
```
