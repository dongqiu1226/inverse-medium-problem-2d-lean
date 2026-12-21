import FamilyAcceptance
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

namespace SectionThree
open Helmholtz.Concentration.Shortening.Rounding.Evolution (SurfaceTheorem SignedCollar)
open Helmholtz.Concentration.Shortening.Rounding.Trace (SmoothComposition)




/-- The domain is chosen from the family alone. No representative is
prescribed and no existence claim is made on an unobserved coefficient. -/
def observable (S : Set Data.Medium) : Set Data.Medium :=
  {m | m ∈ S ∧ ∃ G : Data.Forward, ForwardProblem {m} G}

theorem representative (S : Set Data.Medium) :
    ∃ F : Data.Forward, ForwardProblem (observable S) F := by
  classical
  let F : Data.Forward := fun m =>
    if hm : m ∈ observable S then (Classical.choose hm.2) m else 0
  refine ⟨F,?_⟩
  intro m hm k hk
  have he : F m = (Classical.choose hm.2) m := dif_pos hm
  rw [he]
  exact (Classical.choose_spec hm.2) m (mem_singleton m) k hk

theorem reading_unique (c : ClassicalFacts Y) {F G : Data.Forward}
    (hf : ForwardProblem S F) {m : Data.Medium} (hm : m ∈ S)
    (reg : ContDiff ℝ 1 m.n) (g : ForwardProblem {m} G) :
    ∀ k : ℝ, 0 < k → F m k = G m k := by
  have hs : {m} ⊆ S := singleton_subset_iff.mpr hm
  have h : ForwardProblem {m} F := fun n hn => hf n (hs hn)
  apply Helmholtz.Acoustic.forward_unique h g _ m (mem_singleton m)
  intro n hn k hk θ v w
  have en : n = m := mem_singleton_iff.mp hn
  subst n
  exact Helmholtz.Simple.Diff.Regularization.fixed_unique c (a:=m) reg hk

set_option maxHeartbeats 4000000

/-- A moving measurement window controls the mean without assuming that
its supremum is a bound. Both L² readings are continuous on that window. -/
theorem moving_mean (c : ClassicalFacts Y) {G H : Data.Forward}
    {m n : Data.Medium} (g : ForwardProblem {m} G) (h : ForwardProblem {n} H)
    (hm : ContDiff ℝ 1 m.n) (hn : ContDiff ℝ 1 n.n)
    {κ K : ℝ} (hk : 0 < κ) (hl : κ ≤ α*K) (hu : α*K < K) :
    bandMean (observedError G H m n) (α*K) K ≤
      Data.maximum (observedError G H m n) (Icc κ K) := by
  let e := observedError G H m n
  have hc : ContinuousOn e (Icc κ K) :=
    ((forward_continuous c g (mem_singleton m) hm).sub
      (forward_continuous c h (mem_singleton n) hn)).norm.mono
        (fun _ hx => hk.trans_le hx.1)
  have incl : Icc (α*K) K ⊆ Icc κ K := fun _ hx => ⟨hl.trans hx.1,hx.2⟩
  have hi : IntegrableOn e (Icc (α*K) K) := (hc.mono incl).integrableOn_compact isCompact_Icc
  have hb := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  let δ := Data.maximum e (Icc κ K)
  change (∫ t in Icc (α*K) K, e t) / (K-α*K) ≤ δ
  apply (div_le_iff₀ (sub_pos.mpr hu)).mpr
  calc
    _ ≤ ∫ _t in Icc (α*K) K, δ :=
      setIntegral_mono_on hi (integrableOn_const measure_Icc_lt_top.ne)
        measurableSet_Icc (fun t ht => le_csSup hb (mem_image_of_mem e (incl ht)))
    _ = δ * (K-α*K) := by
      rw [setIntegral_const,Real.volume_real_Icc_of_le hu.le,smul_eq_mul,mul_comm]

/-- Constants are selected before the two independent singleton experiments.
The mean and the moving-window corollary use the same actual readings. -/
def SeparateBand (S : Set Data.Medium) (α K₀ : ℝ) : Prop :=
  ∃ C₀ C c J D d r : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < c ∧ 1 < J ∧ 0 < D ∧ 0 < d ∧ 0 < r ∧
    ∀ K : ℝ, K₀ ≤ K → ∀ m ∈ S, ∀ n ∈ S, ∀ G H : Data.Forward,
    ForwardProblem {m} G → ForwardProblem {n} H →
      FourierBallBound (halfBall (mediumProfile m n)) K
        (bandMean (observedError G H m n) (α*K) K)
        (negativeNorm (mediumProfile m n)) C₀ C c ∧
      ∀ κ δ : ℝ, 0 < κ → κ ≤ α*K → 0 < δ →
        Data.maximum (observedError G H m n) (Icc κ K) ≤ δ → J*K ≤ radius K δ →
        halfBall (mediumProfile m n) (2*d*radius K δ) ≤ D*Real.exp (-r*radius K δ)


/-- Transfer to the actual §4 system, even when its disk and frequency
floor differ from those used to bound the auxiliary resolvent in §2. -/
theorem transfer_approximation (c : ClassicalFacts Y) (ha : 0 < a)
    (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (reg : ∀ u ∈ S, ContDiff ℝ 1 u.n)
    {D T L L' : ℝ} {R R' : Operators} {U U' : Set Medium}
    (hR : PhysicalCuts R U L) (hR' : PhysicalCuts R' U' L')
    (hi : media S ⊆ U) (hi' : media S ⊆ U')
    (hL : 17/16 < L) (hL' : 17/16 < L')
    (hα : 0 < α) (hK₀ : 0 < K₀) (ap : OperatorApproximation S α K₀ D T R) :
    OperatorApproximation S α K₀ D T R' := by
  obtain ⟨B,d,hB,hd,h⟩ := ap
  refine ⟨B,d,hB,hd,?_⟩
  intro K hK N hN hN' k hk n hn z V hv
  obtain ⟨g,hg,ht⟩ := h K hK N hN hN' k hk n hn z V hv
  have hp := (mul_pos hα (hK₀.trans_le hK)).trans_le hk.1
  have hm : n.n ∈ media S := ⟨n,hn,rfl⟩
  have he : Eligible a n.n :=
    ⟨reg n hn,fun x => (hb n hn x).1,fun x hx => n.exterior x (by linarith)⟩
  have eq := total_unique c.unique ha he hp (hR.total n.n (hi hm) k hp)
    (hR'.total n.n (hi' hm) k hp) g
  refine ⟨g,hg,ht.change ?_⟩
  filter_upwards [cut_agrees (hR.cut n.n (hi hm) k hp) hL g,
    cut_agrees (hR'.cut n.n (hi' hm) k hp) hL' g] with x hx hy hx'
  rw [Pi.sub_apply,Pi.sub_apply,hx hx'.le,hy hx'.le,eq]

theorem physical_readings (shortening : SurfaceTheorem) (tube : SignedCollar)
    (composition : SmoothComposition) (c : ClassicalFacts Y)
    (ha : 0 < a) (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, FullC11 M u ∨ PlaneH52 M u)
    (hn : ∀ m ∈ limits S a b, Helmholtz.Concentration.Shortening.Rounding.Coarse.Nontrapping m) :
    ∃ (H : ℝ) (R : Operators) (D T : ℝ), 0 < H ∧ 0 < D ∧ 0 < T ∧
      PhysicalCuts R (SectionTwo.enlarged (limits S a b) stencilLaw H) 8 ∧
      (∀ k₀ : ℝ, 0 < k₀ → ∃ C : ℝ, 0 < C ∧
        BoundedCuts R (SectionTwo.enlarged (limits S a b) stencilLaw H) 8 k₀ C) ∧
      FullLift (limits S a b) D T ∧
      ∀ α K₀ : ℝ, 0 < α → α < 1 → 0 < K₀ →
        (∀ (R' : Operators) (U : Set Medium) (L : ℝ), PhysicalCuts R' U L →
          media S ⊆ U → 17/16 < L → OperatorApproximation S α K₀ D T R') ∧
        SeparateBand S α K₀ := by
  have o : CoreOptics :=
    ⟨Helmholtz.Concentration.Shortening.Rounding.Coarse.Peano.linearPeano,
      shortening,tube,composition⟩
  have prior : ∀ u ∈ S, C11 M u ∨ Sobolev (5/2) M u := fun u hu =>
    (hp u hu).imp (fun p => (prior_c11 hM).mpr p.to_prior) (prior_h52 hM).mpr
  obtain ⟨⟨H,hH,cuts⟩,⟨D,T,hD,hT,hL,bands⟩,_⟩ :=
    closure_from_family shortening tube composition c ha hb hM prior hn
  obtain ⟨R,hR,hB⟩ := cuts 8 (by norm_num)
  obtain ⟨_,_,reg,_⟩ := SectionTwo.joint_modulus o hM prior
  have hi := (SectionTwo.lemma_2_1_family o ha hb hM prior).1
  have hsub : media (observable S) ⊆ limits S a b := by
    rintro _ ⟨n,hn,rfl⟩
    exact hi ⟨n,hn.1,rfl⟩
  obtain ⟨F,hf⟩ := representative S
  refine ⟨H,R,D,T,hH,hD,hT,hR,hB,hL,?_⟩
  intro α K₀ hα hu hK₀
  have ap := operator_approximation (S:=S) (T:=T) (b:=b) c hR hB
    (fun _ h => Or.inl (hi h)) (by norm_num) hα hu hK₀ hD.le reg
    (fun n hn x => (hb n hn x).2)
  obtain ⟨⟨C₀,C,c₁,h₀,hC,hc,p⟩,J,A,d,r,hJ,hA,hd,hr,q⟩ :=
    measured ((bands α K₀ hα hu hK₀).2 (media (observable S)) hsub) hα hK₀
  refine ⟨fun R' U L hr' hu' hl' => transfer_approximation c ha hb reg hR hr'
    (fun _ h => Or.inl (hi h)) hu' (by norm_num) hl' hα hK₀ ap,C₀,C,c₁,J,A,d,r,h₀,hC,hc,hJ,hA,hd,hr,?_⟩
  intro K hK m hm n hn' G W g w
  have hm' : m ∈ observable S := ⟨hm,G,g⟩
  have hn₂ : n ∈ observable S := ⟨hn',W,w⟩
  have hpos := hK₀.trans_le hK
  have he : bandMean (mismatch F m n) (α*K) K =
      bandMean (observedError G W m n) (α*K) K := by
    unfold bandMean
    apply congrArg (· / (K-α*K))
    apply setIntegral_congr_fun measurableSet_Icc
    intro k hk
    have hk' := (mul_pos hα hpos).trans_le hk.1
    rw [mismatch,observedError,
      reading_unique c hf hm' (reg m hm) g k hk',
      reading_unique c hf hn₂ (reg n hn') w k hk']
  constructor
  · rw [← he]
    exact p F hf K hK m hm' n hn₂
  intro κ δ hk hl hδ hobs hQ
  apply q F hf K hK m hm' n hn₂ δ hδ _ hQ
  rw [he]
  exact (moving_mean c g w (reg m hm) (reg n hn') hk hl
    (mul_lt_of_lt_one_left hpos hu)).trans hobs

#print axioms physical_readings

end SectionThree
end Helmholtz.Main
end

noncomputable section
open Set Filter MeasureTheory
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.StaticConstruction.Standard
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Nontrapping.PhysicalPrior
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Paper.Window (HankelProfile)
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Concentration.Shortening.Rounding.Evolution (SurfaceTheorem SignedCollar)
open Helmholtz.Nontrapping.ShellGain.Annulus (Annular)
open Helmholtz.Concentration.Shortening.Rounding.Trace (SmoothComposition)
namespace Helmholtz.Main
open SectionThree (observable representative reading_unique)
set_option maxHeartbeats 4800000

/-- Pull all four observation statements back to the original family.
Each singleton experiment certifies its own membership. -/
theorem rates_on_readings {S : Set Medium} {s r q : ℝ}
    (h : UniformRates (observable S) s r q) : UniformRates S s r q := by
  constructor
  · intro k K₀ hk hK
    obtain ⟨C,hC,p⟩ := h.fixed k K₀ hk hK
    exact ⟨C,hC,fun m hm n hn G H g t =>
      p m ⟨hm,G,g⟩ n ⟨hn,H,t⟩ G H g t⟩
  · intro k K₀ α hk hK hα hu
    obtain ⟨σ,C,hσ,hC,p⟩ := h.moving k K₀ α hk hK hα hu
    exact ⟨σ,C,hσ,hC,fun m hm n hn G H g t =>
      p m ⟨hm,G,g⟩ n ⟨hn,H,t⟩ G H g t⟩
  · intro k hk
    obtain ⟨C,D,hC,hD,p⟩ := h.full k hk
    exact ⟨C,D,hC,hD,fun m hm n hn G H g t =>
      p m ⟨hm,G,g⟩ n ⟨hn,H,t⟩ G H g t⟩
  exact fun x y hx hy m hm n hn G H g t =>
    h.unique x y hx hy m ⟨hm,G,g⟩ n ⟨hn,H,t⟩ G H g t

/-- A full experiment restricts both to the observable family and to
each singleton. The symbol and constants precede this restriction. -/
theorem block_on_readings {S : Set Medium} {ℓ : ℝ → ℂ}
    (h : Block41.Uniform (observable S) ℓ) : Block41.Uniform S ℓ := by
  obtain ⟨T,a,b,C,d,L,sym,ha,hb,hC,hd,hL,p⟩ := h
  refine ⟨T,a,b,C,d,L,sym,ha,hb,hC,hd,hL,?_⟩
  intro G g u hu v hv
  have incl : S ⊆ observable S := by
    intro m hm
    exact ⟨hm,G,fun n hn => g n ((singleton_subset_iff.mpr hm) hn)⟩
  exact p G (fun n hn => g n hn.1) u (incl hu) v (incl hv)

theorem stability_on_readings {Y : Radial.Profile} {Q : Quantizer}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts Y) (ordinary : Fixed.Euclidean.Rules Q)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP Y) (spec : PositiveSpectralTheorem)
    (hankel : ∃ V, HankelProfile 1 (Y 0) V) :
    PhysicalStability ∧ Block41.Proposition41 := by
  have o : CoreOptics := ⟨Peano.linearPeano,shortening,tube,composition⟩
  have hj := Helmholtz.Instability.P1HS.Cone.Source.BesselFlux.normalization c
  obtain ⟨_,p,z,f,t,l⟩ := ordinary.reduce
  have both (S : Set Medium) :
      (FamilyHypotheses S FullC11 → UniformRates S 2 (4/5) 2 ∧
        ∀ ℓ, Block41.Cut ℓ → Block41.Uniform S ℓ) ∧
      (FamilyHypotheses S PlaneH52 → UniformRates S (5/2) (3/4) (3/2) ∧
        ∀ ℓ, Block41.Cut ℓ → Block41.Uniform S ℓ) := by
    obtain ⟨F,hf⟩ := representative S
    have transfer {s r q : ℝ} (h : PaperRates (observable S) F s r q) :
        UniformRates S s r q ∧ ∀ ℓ, Block41.Cut ℓ → Block41.Uniform S ℓ := by
      obtain ⟨_,_,_,_,_,reg,_⟩ := h.geometry
      refine ⟨rates_on_readings (h.uniform_of_readings
        (fun m hm _ g => reading_unique c hf hm (reg m hm).1 g)),?_⟩
      intro ℓ cut
      apply block_on_readings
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
    have esc (a b : ℝ) (hb : ∀ n ∈ S, ∀ x, a ≤ n.n x ∧ n.n x ≤ b)
        (hn : ∀ m ∈ limits S a b, Nontrapping m) : Escapes (observable S) := by
      rintro m hd ⟨v,hv,ht⟩
      exact escapes_of_limits hb hn m hd ⟨v,fun i => (hv i).1,ht⟩
    constructor
    · rintro ⟨a,b,M,ha,hM,hb,hn,hp⟩
      exact transfer ((theorem_1_1_physical o c hj p z f t l speed lap spec hankel
        ha (fun n h => hb n h.1) (esc a b hb hn) hM hf).1
          (fun n h => (prior_c11 hM).mpr (hp n h.1).to_prior))
    rintro ⟨a,b,M,ha,hM,hb,hn,hp⟩
    exact transfer ((theorem_1_1_physical o c hj p z f t l speed lap spec hankel
      ha (fun n h => hb n h.1) (esc a b hb hn) hM hf).2
        (fun n h => (prior_h52 hM).mpr (hp n h.1)))
  refine ⟨fun S => ⟨fun h => ((both S).1 h).1,fun h => ((both S).2 h).1⟩,?_⟩
  intro S h
  exact h.elim (fun h₁ => ((both S).1 h₁).2) (fun h₂ => ((both S).2 h₂).2)

#print axioms stability_on_readings


end Helmholtz.Main
end

