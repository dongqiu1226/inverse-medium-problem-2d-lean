import PhysicalRays
import StabilityAndBlock

/-! One experiment supplies the rows of Proposition 4.1 and both
Theorem 1.1 rate statements. The full forward problem is solved first. -/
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

theorem rates_in_experiment {Y : Radial.Profile} {S : Set Medium} {F : Forward}
    {a b W L V J K : ℝ} {D : Operators} {U : Set Arc.Coeff}
    (o : CoreOptics) (c : ClassicalFacts Y)
    (ha : 0 < a) (hb : ∀ m ∈ S, ∀ x, a ≤ m.n x ∧ m.n x ≤ b)
    (he : Escapes S) (hW : 0 ≤ W) (hf : ForwardProblem S F)
    (E : Arc.Experiment S (limits S a b) U Arc.stencilLaw Y D a V J L K 1 (min a 1/2)) :
    ((∀ m ∈ S, C11 W m) → PaperRates S F 2 (4/5) 2) ∧
    ((∀ m ∈ S, Sobolev (5/2) W m) → PaperRates S F (5/2) (3/4) (3/2)) := by
  constructor
  · intro hp
    obtain ⟨cap,raw⟩ := E.c11_block hW hp
    obtain ⟨C,hC,grad⟩ := E.poisson
    have geo := geometry_c11 o.expand ha hb hW hp he
    have rows := inputs c grad hC (prior_c11_class ha hb hW hp)
      E.physics.lower E.physics.radius E.physics.cuts E.flight.floor E.include_raw hf
      (fun _ _ hlo _ => any_band cap hlo _) raw
    obtain ⟨Z⟩ := from_rows c geo hf (s:=2) (P:=3*ballCost W) (by norm_num)
      (by unfold ballCost; positivity) (fun _ hu _ hv => Helmholtz.Nontrapping.PhysicalPrior.prior_c11 hW (hp _ hu) (hp _ hv)) rows
    refine paper_rates c hf geo
      (by norm_num) (by norm_num) ?_ Z ?_
    · exact fun _ hk => Rows.bounded c E.physics.lower E.physics.cuts E.flight.floor
        E.include_raw hf cap hk
    · apply rates_of_windows (by norm_num) (by norm_num) (by norm_num)
      intro k K₀ α hk hK hα hu
      exact physical_c11 hk hK hα hu hW hp c geo hf Z
  · intro hp
    obtain ⟨cap,raw⟩ := E.sobolev_block hW hp
    obtain ⟨C,hC,grad⟩ := E.poisson
    have geo := geometry_h52 o.expand ha hb hW hp he
    have rows := inputs c grad hC (prior_h52_class o.expand hb hW hp)
      E.physics.lower E.physics.radius E.physics.cuts E.flight.floor E.include_raw hf
      (fun _ _ hlo _ => any_band cap hlo _) raw
    obtain ⟨Z⟩ := from_rows c geo hf (s:=5/2) (P:=2*W) (by norm_num)
      (by positivity) (fun _ hu _ hv => prior_pair (hp _ hu) (hp _ hv)) rows
    refine paper_rates c hf geo
      (by norm_num) (by norm_num) ?_ Z ?_
    · exact fun _ hk => Rows.bounded c E.physics.lower E.physics.cuts E.flight.floor
        E.include_raw hf cap hk
    · apply rates_of_windows (by norm_num) (by norm_num) (by norm_num)
      intro k K₀ α hk hK hα hu
      exact physical_h52 hk hK hα hu hW hp c geo hf Z


theorem readings_in_experiment {Y : Radial.Profile} {S : Set Medium} {F : Forward}
    {s r q : ℝ} (c : ClassicalFacts Y) (hf : ForwardProblem S F) (h : PaperRates S F s r q) :
    UniformRates S s r q ∧ ∀ ℓ, Block41.Cut ℓ → Block41.Uniform S ℓ := by
  obtain ⟨_,_,_,_,_,reg,_⟩ := h.geometry
  refine ⟨(h.uniform_of_readings
    (fun m hm _ g => reading_unique c hf hm (reg m hm).1 g)),?_⟩
  intro ℓ cut
  refine Block41.independent hf (fun m hm _ hk _ _ _ =>
    Helmholtz.Simple.Diff.Regularization.fixed_unique c (a:=m) (reg m hm).1 hk) ?_
  let φ := fun z : Data.Plane => ℓ ‖z‖
  have ann : Annular φ := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := cut.2.1 (subset_tsupport φ (show z ∈ Function.support φ from hz))
    exact ⟨h₁.le,h₂.le⟩
  have compact : HasCompactSupport φ := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:Data.Plane) 4)
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    exact hz (by simpa using (cut.2.1 ht).2.le)
  obtain ⟨T,a,b,C,d,L,sym,ha,hb,hC,hd,hL,H⟩ :=
    h.proposition_4_1 cut.1.continuous compact ann
  refine ⟨T,a,b,C,d,L,sym,ha,hb,hC,hd,hL,?_⟩
  intro u hu v hv j hh hs
  have cont : ContinuousOn (mismatch F u v) (Icc (a/j) (b/j)) :=
    ((forward_continuous c hf hu (reg u hu).1).sub
      (forward_continuous c hf hv (reg v hv).1)).norm.mono
        (fun _ hx => (div_pos ha hh).trans_le hx.1)
  exact ⟨(cont.pow 2).integrableOn_compact isCompact_Icc,H u hu v hv j hh hs⟩

def JointFamily (Y : Radial.Profile) (F : Forward) (Q : Quantizer)
    (A : Set Medium) (l u M : ℝ) (Z : Set Phase) : Prop :=
    ForwardProblem A F ∧
    ∃ (S : ℝ) (D : Operators) (V : ℝ), 5 ≤ S ∧ (∀ z ∈ Z, ‖z.1‖+2 ≤ S) ∧
      (∃ (U : Set Arc.Coeff) (J K : ℝ),
        Arc.Experiment A (limits A l u) U Arc.stencilLaw Y D l V J S K 1 (min l 1/2)) ∧
      Evaluation.RoughDecay A Arc.stencilLaw ∧
      Evaluation.ShortAction A Arc.stencilLaw Q ∧
      ((∀ n ∈ A, C11 M n) → PaperRates A F 2 (4/5) 2 ∧ UniformRates A 2 (4/5) 2 ∧
        ∀ ℓ, Block41.Cut ℓ → Block41.Uniform A ℓ) ∧
      ((∀ n ∈ A, Sobolev (5/2) M n) → PaperRates A F (5/2) (3/4) (3/2) ∧
        UniformRates A (5/2) (3/4) (3/2) ∧ ∀ ℓ, Block41.Cut ℓ → Block41.Uniform A ℓ) ∧
      Arc.LocalClocks A D S ∧ Arc.FullDiskRows D Arc.stencilLaw A ∧
      Measured.ComplexGram.PrescribedBand A Z D S ∧
      Arc.PaperLongFamily A (limits A l u) Arc.stencilLaw D l V S ∧
      ∀ w : Arc.Coeff, ContDiff ℝ 1 w →
        (∃ v : ℕ → Medium, (∀ i, v i ∈ A) ∧ convergesC1 (fun i => (v i).n) w) →
        ∀ (a b : ℝ) (χ : ℝ → ℝ), TimeGap.Energy χ a b →
          PaperAt D Arc.stencilLaw A w Z χ S a b

/-- The forward representative and the left quantizer precede the choice
of family, the momentum window, the measurement floor and the cutoffs. -/
def AllFamilies (Y : Radial.Profile) (F : Forward) (Q : Quantizer) : Prop :=
  ∀ (A : Set Medium) (l u M : ℝ), 0 < l →
    (∀ n ∈ A, ∀ x, l ≤ n.n x ∧ n.n x ≤ u) →
    (∀ m ∈ limits A l u, Helmholtz.Concentration.Shortening.Rounding.Coarse.Nontrapping m) →
    0 ≤ M → ((∀ n ∈ A, RealC11 M n) ∨ (∀ n ∈ A, PlaneH52 M n)) →
    ∀ Z : Set Phase, IsCompact Z → (∀ z ∈ Z, z.2 ≠ 0) → JointFamily Y F Q A l u M Z

theorem joint_families {Y : Radial.Profile} {R : Quantizer}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts Y) {r j : ℕ} (hG : SimpleGreen)
    (hR : WeakFourier R r) (ht : BinaryTaylor R j) (g : TestGarding)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP Y) (spec : PositiveSpectralTheorem)
    (hankel : ∃ V, HankelProfile 1 (Y 0) V) (poisson : B8.PoissonRegularity)
    (H : LaplaceInterior) (L : LocalEmbedding) :
    ∃ (F : Forward) (Q : Quantizer), ForwardProblem differentiableMedia F ∧
      Fixed.Left Q ∧ WeakFourier Q r ∧ AllFamilies Y F Q := by
  obtain ⟨F,hF,_⟩ := one_map (B8.fixed_from_poisson c poisson)
    (Helmholtz.Instability.P1HS.Cone.Source.exterior_proved c) c
  obtain ⟨Q,lq,left,hQ⟩ := realize_left hR
  have rules := physical_rules hG.scalar lq left hQ (hQ.transfer hR ht) (g.positive left)
  have o : CoreOptics := ⟨Peano.linearPeano,shortening,tube,composition⟩
  have hj := Helmholtz.Instability.P1HS.Cone.Source.BesselFlux.normalization c
  obtain ⟨e,q⟩ := physical_interior H L
  obtain ⟨V,hV⟩ := hankel
  have two := HankelJets.two_orders c.relations c.hankel hV
  refine ⟨F,Q,hF,left,hQ,?_⟩
  intro A l u M hl hu hn hM hp Z hk hz
  have prior : ∀ n ∈ A, C11 M n ∨ Sobolev (5/2) M n := by
    intro n h
    exact hp.imp (fun a => (prior_c11 hM).mpr (a n h)) (fun b => (prior_h52 hM).mpr (b n h))
  obtain ⟨_,_,hd,_⟩ := SectionTwo.joint_modulus o hM prior
  have hf : ForwardProblem A F := fun n h => hF n (hd n h)
  obtain ⟨S,D,v,hs,hZ,⟨U,J,K,E⟩,rest⟩ :=
    common_observation o c hj two rules e q speed lap spec ⟨V,hV⟩ hl hu hn hM hp hk hz
  have h := rates_in_experiment o c hl hu (escapes_of_limits hu hn) hM hf E
  refine ⟨hf,S,D,v,hs,hZ,⟨U,J,K,E⟩,Evaluation.rough_decay E e hu,
    Evaluation.short_action E left,?_,?_,rest⟩
  · intro p
    exact ⟨h.1 p,readings_in_experiment c hf (h.1 p)⟩
  intro p
  exact ⟨h.2 p,readings_in_experiment c hf (h.2 p)⟩

theorem AllFamilies.stability {Y : Radial.Profile} {F : Forward} {Q : Quantizer}
    (all : AllFamilies Y F Q) : PhysicalStability ∧ Block41.Proposition41 := by
  have both (S : Set Medium) :
      (FamilyHypotheses S FullC11 → UniformRates S 2 (4/5) 2 ∧
        ∀ ℓ, Block41.Cut ℓ → Block41.Uniform S ℓ) ∧
      (FamilyHypotheses S PlaneH52 → UniformRates S (5/2) (3/4) (3/2) ∧
        ∀ ℓ, Block41.Cut ℓ → Block41.Uniform S ℓ) := by
    constructor
    · rintro ⟨a,b,M,ha,hM,hb,hn,hp⟩
      have pr := fun n h => (hp n h).to_prior
      obtain ⟨_,_,_,_,_,_,_,_,_,rates,_⟩ :=
        all S a b M ha hb hn hM (Or.inl pr) ∅ isCompact_empty (by simp)
      exact (rates (fun n h => (prior_c11 hM).mpr (pr n h))).2
    rintro ⟨a,b,M,ha,hM,hb,hn,hp⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rates,_⟩ :=
      all S a b M ha hb hn hM (Or.inr hp) ∅ isCompact_empty (by simp)
    exact (rates (fun n h => (prior_h52 hM).mpr (hp n h))).2
  refine ⟨fun S => ⟨fun h => ((both S).1 h).1,fun h => ((both S).2 h).1⟩,?_⟩
  intro S h
  exact h.elim (fun h₁ => ((both S).1 h₁).2) (fun h₂ => ((both S).2 h₂).2)

#print axioms joint_families
#print axioms AllFamilies.stability
end Helmholtz.Main
end
