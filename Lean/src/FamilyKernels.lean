import PhysicalLocal
import FinishDGramFamily
import NextA3Diagonal
import Helmholtz.P1S4MeanLimit
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces (Pair Kernel Op Cutoff Trajectory Represents separatedAt)
open Helmholtz.P1S4Resolvent (operator)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.StaticConstruction (ReferenceRules)
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Paper.SmoothRows (smoothAt)

namespace Helmholtz.Main.Evaluation
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

/-- Recover the representative from measurements on shrinking pairs of balls.
This makes the kernel at h independent of all other values of a selector. -/
def physicalKernel (A : Op) (p : Pair) : ℂ :=
  limUnder (𝓝[>] (0:ℝ)) (P1S4Mean.sample A p)

theorem physicalKernel_eq {A : Op} {W : Pair → ℂ} (hw : Continuous W)
    (ha : Represents A W) : physicalKernel A = W := by
  funext p
  exact (P1S4Mean.sample_limit hw ha p).limUnder_eq

/-- Select the orbit using only the coefficient and initial point. -/
def orbit (m : Plane → ℝ) (t : ℝ) (z : Pair) : Pair :=
  if h : ∃ u, Trajectory m z u then h.choose t else z

private theorem orbit_solves {m : Plane → ℝ} {z : Pair}
    (h : ∃ u, Trajectory m z u) : Trajectory m z (fun t => orbit m t z) := by
  simpa only [orbit,dif_pos h] using (show Trajectory m z h.choose from h.choose_spec)

private theorem uniform_cost_of_paths {I : Type} (P : I → ℝ → ℝ → Prop)
    (hp : ∀ σ : ℝ → I, ∃ c : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C ≥ c, P (σ h) h C) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, P i h C := by
  obtain ⟨C,hC,h⟩ := Late.common_cost (Q:=fun i h c _ => P i h c)
    (fun σ => (hp σ).imp fun _ h _ => h)
  exact ⟨C,hC,h 0⟩

/-- All four estimates have thresholds independent of the medium. The flow
and both kernels are fixed before the time, derivative and decay orders. -/
def FamilyPropagation {I : Type} (m : I → ℝ → Plane → ℝ)
    (b d : Kernel) (B D : ℝ → Op) (χ : ℝ → ℝ) (S : Set Pair) (T ε : ℝ) : Prop :=
  let A := fun i => operator (m i) χ
  let F := fun i h t => (B h).comp ((A i h t).comp (ContinuousLinearMap.adjoint (D h)))
  let sep := fun i => separatedAt (m i) (fun h => orbit (m i h)) b d χ ε
  (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i z, Trajectory (m i h) z (fun t => orbit (m i h) t z)) ∧
  (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i t, |t| ≤ T →
    Continuous (physicalKernel (A i h t)) ∧ Continuous (physicalKernel (F i h t)) ∧
    Represents (A i h t) (physicalKernel (A i h t)) ∧
    Represents (F i h t) (physicalKernel (F i h t)) ∧
    (sep i h t → ∀ p ∈ S, ContDiffAt ℝ ∞ (physicalKernel (F i h t)) p)) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i t, |t| ≤ T →
    ∀ p, ‖physicalKernel (A i h t) p‖ ≤ C / h^2) ∧
  ∀ j N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i t, |t| ≤ T →
    sep i h t → ∀ p ∈ S, ‖iteratedFDeriv ℝ j (physicalKernel (F i h t)) p‖ ≤ C*h^N

theorem physical_propagation_family {A : Set Medium} {G U : Set Arc.Coeff}
    {μ : Measure Plane} [IsProbabilityMeasure μ] {δ : ℝ}
    (s : Arc.FlightData A G U μ δ) (hc : ReferenceRules) (e : Interior)
    {b d : Kernel} {B D : ℝ → Op} (hb : Cutoff b B) (hd : Cutoff d D)
    {χ : ℝ → ℝ} (H : Profile χ) {S : Set Pair} (hS : IsCompact S)
    {T ε : ℝ} (hT : 0 < T) (he : 0 < ε) :
    FamilyPropagation (fun v : A => smoothAt μ v.val.n) b d B D χ S T ε := by
  let m := fun v : A => smoothAt μ v.val.n
  let a := fun v => operator (m v) χ
  let f := fun v h t => (B h).comp ((a v h t).comp (ContinuousLinearMap.adjoint (D h)))
  let sep := fun v => separatedAt (m v) (fun h => orbit (m v h)) b d χ ε
  let solves := fun (v : A) (h : ℝ) => ∀ z, Trajectory (m v h) z (fun t => orbit (m v h) t z)
  have sol (σ : ℝ → A) : ∀ᶠ h in 𝓝[>] (0:ℝ), solves (σ h) h := by
    obtain ⟨M⟩ := s.motion σ
    filter_upwards [M.motion.solves] with h hM z
    exact orbit_solves ⟨_,hM z⟩
  let reads := fun (v : A) (h : ℝ) => ∀ t, |t| ≤ T →
    Continuous (physicalKernel (a v h t)) ∧ Continuous (physicalKernel (f v h t)) ∧
    Represents (a v h t) (physicalKernel (a v h t)) ∧
    Represents (f v h t) (physicalKernel (f v h t)) ∧
    (sep v h t → ∀ p ∈ S, ContDiffAt ℝ ∞ (physicalKernel (f v h t)) p)
  let size := fun (v : A) (h C : ℝ) => ∀ t, |t| ≤ T →
    ∀ p, ‖physicalKernel (a v h t) p‖ ≤ C / h^2
  let jets := fun (j N : ℕ) (v : A) (h C : ℝ) => ∀ t, |t| ≤ T → sep v h t →
    ∀ p ∈ S, ‖iteratedFDeriv ℝ j (physicalKernel (f v h t)) p‖ ≤ C*h^N
  have path (σ : ℝ → A) :
      (∀ᶠ h in 𝓝[>] (0:ℝ), reads (σ h) h) ∧
      (∃ c : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C ≥ c, size (σ h) h C) ∧
      ∀ j N : ℕ, ∃ c : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C ≥ c, jets j N (σ h) h C := by
    obtain ⟨X,W,_,_,_,_,_,_,_,_,_,_,_,hr,hsm,⟨c,_,hc'⟩,hj⟩ :=
      WFA0.propagation_of_powers (s.smooth σ) (s.unique σ)
        (fun h => orbit (m (σ h) h)) (sol σ) hb hd H hS hT he
        (fixed_powers e (s.smooth σ)) (power_rows e (s.smooth σ))
        (hc.calculus _ b d B D χ T ε (s.smooth σ) hb hd H hT.le he)
    have rep : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
        physicalKernel (a (σ h) h t) = X h t ∧ physicalKernel (f (σ h) h t) = W h t := by
      filter_upwards [hr] with h hr' t ht
      obtain ⟨hx,hw,ha,hf⟩ := hr' t ht
      exact ⟨physicalKernel_eq hx ha,physicalKernel_eq hw hf⟩
    refine ⟨?_,⟨c,?_⟩,?_⟩
    · filter_upwards [hr,hsm,rep] with h hr' hs' he' t ht
      rw [(he' t ht).1,(he' t ht).2]
      obtain ⟨hx,hw,ha,hf⟩ := hr' t ht
      exact ⟨hx,hw,ha,hf,hs' t ht⟩
    · filter_upwards [hc',rep] with h hs' he' C hC t ht p
      rw [(he' t ht).1]
      exact (hs' t ht p).trans (div_le_div_of_nonneg_right hC (sq_nonneg _))
    intro j N
    obtain ⟨L,_,hl⟩ := hj j N
    refine ⟨L,?_⟩
    filter_upwards [hl,rep,self_mem_nhdsWithin] with h hs' he' hh C hC t ht ht' p hp
    rw [(he' t ht).2]
    exact (hs' t ht ht' p hp).trans
      (mul_le_mul_of_nonneg_right hC (pow_nonneg (le_of_lt (show 0 < h from hh)) N))
  obtain ⟨_,_,h⟩ := uniform_cost_of_paths (fun v h _ => solves v h ∧ reads v h)
    (fun σ => ⟨0,((sol σ).and (path σ).1).mono fun _ hp _ _ => hp⟩)
  exact ⟨h.mono fun _ hh v => (hh v).1,h.mono fun _ hh v => (hh v).2,
    uniform_cost_of_paths size (fun σ => (path σ).2.1),
    fun j N => uniform_cost_of_paths (jets j N) (fun σ => (path σ).2.2 j N)⟩

#print axioms physical_propagation_family

open Helmholtz.P1S4Regular (Cutoffs)
open Helmholtz.P1S4Actual
open Helmholtz.ShortSymbol (Symbol principal RegularLevel)
open Helmholtz.P1S4Quantize (Quantized)
open Helmholtz.P1ShortJoin (integrated)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open scoped Real

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048

open Helmholtz.StaticConstruction.Standard (Quantizer)

/-- Left quantization agrees exactly with the physical Fourier cutoff.
No asymptotic comparison, loss of derivatives or choice of a scale threshold. -/
theorem quantizer_fixed {Q : Quantizer} (q : StaticConstruction.Standard.Fixed.Left Q)
    {b : Symbol} (hb : Pure b) {h : ℝ} (hh : 0 < h) :
    Q h (lift b) = fixedOp b h := by
  obtain ⟨_,_,ht⟩ := budget hb.smooth hb.compact
  apply q.fourier _ hh _ _ ht.smooth
  · change HasCompactSupport (Complex.ofRealCLM ∘ Function.uncurry b)
    exact hb.compact.comp_left rfl
  intro f
  filter_upwards [(hb.realizes hh).acts f] with p hp
  exact ⟨ht.integrable hh f p,hp.trans (hb.pairs hh p f)⟩

/-- Reconstructing the propagated kernel from its ball averages with the
same quantizer gives the exact physical rows used in the Gram estimates. -/
theorem physicalKernel_fixed {Q : Quantizer} (q : StaticConstruction.Standard.Fixed.Left Q)
    {b d : Symbol} (hb : Pure b) (hd : Pure d) {h : ℝ} (hh : 0 < h)
    (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (t : ℝ) :
    physicalKernel ((Q h (lift b)).comp ((operator m χ h t).comp
      (ContinuousLinearMap.adjoint (Q h (lift d))))) = physical m b d χ h t := by
  rw [quantizer_fixed q hb hh,quantizer_fixed q hd hh]
  exact physicalKernel_eq
    (P1S4Embed.smooth_kernel (hb.realizes hh) (hd.realizes hh) (operator m χ h t)).continuous
    (P1S4Embed.actual (hb.realizes hh) (hd.realizes hh) (operator m χ h t))

#print axioms physicalKernel_fixed

/-- One compact support for the entire family. Each derivative bound is
uniform over all ordered pairs of media, without any closeness assumption. -/
theorem physical_symbol_family {A : Set Medium} {G U : Set Arc.Coeff}
    {μ : Measure Plane} [IsProbabilityMeasure μ] {δ r R η : ℝ}
    (s : Arc.FlightData A G U μ δ) {b d : Symbol} {χ : ℝ → ℝ}
    (hw : Cutoffs b d χ r R η) :
    let a := fun (i : ↥A × ↥A) h =>
      principal (smoothAt μ i.1.val.n h) (smoothAt μ i.2.val.n h) b d χ
    (∃ K : Set Interfaces.Pair, IsCompact K ∧ ∀ i h x ξ, (x,ξ) ∉ K → a i h x ξ = 0) ∧
    ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i x ξ,
      ContDiffAt ℝ ∞ (a i h x) ξ ∧
      DifferentiableAt ℝ (fun y => iteratedFDeriv ℝ j (a i h y) ξ) x ∧
      ‖iteratedFDeriv ℝ j (a i h x) ξ‖ ≤ C ∧
      ‖fderiv ℝ (fun y => iteratedFDeriv ℝ j (a i h y) ξ) x‖ ≤ C := by
  intro a
  obtain ⟨K,hK,hz⟩ := hw.compact
  refine ⟨⟨K,hK,fun _ _ => hz _ _⟩,?_⟩
  intro j
  let bound := fun (i : ↥A × ↥A) h (C : ℝ) => ∀ x ξ,
      ContDiffAt ℝ ∞ (a i h x) ξ ∧
      DifferentiableAt ℝ (fun y => iteratedFDeriv ℝ j (a i h y) ξ) x ∧
      ‖iteratedFDeriv ℝ j (a i h x) ξ‖ ≤ C ∧
      ‖fderiv ℝ (fun y => iteratedFDeriv ℝ j (a i h y) ξ) x‖ ≤ C
  apply uniform_cost_of_paths bound
  intro σ
  obtain ⟨c,_,hc⟩ := P1S4Symbol.momentum (s.smooth fun h => (σ h).1)
    (s.smooth fun h => (σ h).2) hw j
  refine ⟨c,?_⟩
  filter_upwards [hc] with h hh C hC x ξ
  obtain ⟨hp,hq,h₁,h₂⟩ := hh x ξ
  exact ⟨hp,hq,h₁.trans hC,h₂.trans hC⟩

#print axioms physical_symbol_family

/-- The same duration works for the whole family and all input symbols.
Both operators act by the specified time integral at the very same scale
as the left quantization, even for a pair selected separately at each h. -/
theorem physical_short_family {A : Set Medium} {G U : Set Arc.Coeff}
    {μ : Measure Plane} [IsProbabilityMeasure μ]
    {Y : Radial.Profile}
    {D : HourD.Operators} {l u L S₀ K k₀ δ r R η : ℝ}
    (P : Arc.Experiment A G U μ Y D l u L S₀ K k₀ δ) :
    0 < r → 0 < R → 0 < η →
    ∃ τ : ℝ, 0 < τ ∧ ∀ (b d : Symbol) (χ : ℝ → ℝ), Profile χ →
    Cutoffs b d χ r R η → (∀ x ξ, d x ξ ≠ 0 → ‖ξ‖ ≤ R) →
    ∀ e f : Symbol, Pure e → Pure f → ∀ W : Plane → ℂ, Continuous W → HasCompactSupport W →
    ∀ w : ℝ → ℂ, ContDiff ℝ 1 w → HasCompactSupport w → w 0 = 1 →
    (∀ t, w t ≠ 0 → |t| ≤ τ) →
    let m := fun v : A => smoothAt μ v.val.n
    let a := fun (i : ↥A × ↥A) h => principal (m i.1 h) (m i.2 h) b d χ
    let T := fun (i : ↥A × ↥A) => two (m i.1) (m i.2) b d e f χ w
    let V := fun (i : ↥A × ↥A) => restricted (m i.1) (m i.2) b d χ W w
    let F := fun x => W x ^ 2
    (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i : ↥A × ↥A,
      RegularLevel (m i.1 h) (m i.2 h) b d χ ∧
      All (integralOp (T i) h) (integrated (T i) h) ∧
      All (integralOp (V i) h) (integrated (V i) h) ∧
      Quantized (a i h) h F (quantization F h (a i h))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, ‖integralOp (T i) h‖ ≤ C) ∧
    ∀ ν : ℝ, 0 < ν → ν < 1 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i,
      ‖integralOp (V i) h - quantization F h (a i h)‖ ≤ C * h ^ ν := by
  intro hr hR hη
  have hl := half_pos P.co.lower
  have hu : 0 < 2*u := mul_pos (by norm_num) (P.co.lower.trans_le P.co.upper)
  have hτ := Early.duration_pos hl hu hu hr hR hη
  refine ⟨Early.duration (l/2) (2*u) (2*u) r R η / (2*π),by positivity,?_⟩
  intro b d χ H hw hd e f he hf W hW hk w hw' hkw hzero htime m a T V F
  have hb : Pure b := ⟨hw.bSmooth,hw.bCompact⟩
  have hj : Pure d := ⟨hw.dSmooth,hw.dCompact⟩
  have hkF : HasCompactSupport F := by
    simp only [F,sq]
    exact hk.mul_left
  let acts := fun (i : ↥A × ↥A) (h : ℝ) =>
    RegularLevel (m i.1 h) (m i.2 h) b d χ ∧
    All (integralOp (T i) h) (integrated (T i) h) ∧
    All (integralOp (V i) h) (integrated (V i) h) ∧
    Quantized (a i h) h F (quantization F h (a i h))
  have path (σ : ℝ → ↥A × ↥A) :
      (∀ᶠ h in 𝓝[>] (0:ℝ), acts (σ h) h) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ‖integralOp (T (σ h)) h‖ ≤ c) ∧
      ∀ ν : ℝ, 0 < ν → ν < 1 → ∃ c : ℝ, 0 < c ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
        ‖integralOp (V (σ h)) h - quantization F h (a (σ h) h)‖ ≤ c * h ^ ν := by
    let σ₁ := fun h => (σ h).1
    let σ₂ := fun h => (σ h).2
    obtain ⟨M⟩ := P.flight.motion σ₁
    obtain ⟨N⟩ := P.flight.motion σ₂
    have hm := M.motion.smooth
    have hn := N.motion.smooth
    have out := Early.uniform_local P.reference.calculus M.motion N.motion hl hu hu
      (P.co.moving_range P.flight.unit σ₁) (P.co.moving_range P.flight.unit σ₂)
      H hw hd e f he hf W hW hk w hw' hkw hzero htime
    let m₁ := Arc.pathAt μ σ₁
    let m₂ := Arc.pathAt μ σ₂
    let t' := two m₁ m₂ b d e f χ w
    let v' := restricted m₁ m₂ b d χ W w
    have hT (h : ℝ) : integrated (T (σ h)) h = integrated t' h := by
      funext p
      simp only [integrated,T,t',two,P1S4Short.cut,P1S4Actual.paired,P1S4Resolvent.operator,m,m₁,m₂,Arc.pathAt,σ₁,σ₂]
    have hV' (h : ℝ) : integrated (V (σ h)) h = integrated v' h := by
      funext p
      simp only [integrated,V,v',restricted,P1S4Short.cut,twist,core,m,m₁,m₂,Arc.pathAt,σ₁,σ₂]
    have t_eq (h : ℝ) : integralOp (T (σ h)) h = integralOp t' h :=
      congrArg (fun K => if H : ∃ A, All A K then H.choose else 0) (hT h)
    have v_eq (h : ℝ) : integralOp (V (σ h)) h = integralOp v' h :=
      congrArg (fun K => if H : ∃ A, All A K then H.choose else 0) (hV' h)
    refine ⟨?_,?_,?_⟩
    rotate_left
    · obtain ⟨c,hc,hb'⟩ := out.2.2.2.1
      refine ⟨c,hc,?_⟩
      filter_upwards [hb'] with h h'
      rw [t_eq h]
      exact h'
    · intro ν hv hv'
      obtain ⟨c,hc,hb'⟩ := out.2.2.2.2 ν hv hv'
      refine ⟨c,hc,?_⟩
      filter_upwards [hb'] with h h'
      rw [v_eq h]
      exact h'
    have hA := paired_cont hm H hb he continuous_id
    have hB := paired_cont hn H hj hf continuous_neg
    have hU := (core_freezing hm H hb).1
    have hV := (core_freezing hn H hj).1
    have hQ := principal_quantization hm hn hw (hW.pow 2) hkF
    filter_upwards [self_mem_nhdsWithin,out.1,hA,hB,paired_support hb he (Arc.pathAt μ σ₁) χ id,
      hU.continuous hW continuous_id,hV.continuous hW (show Continuous (Neg.neg : ℝ → ℝ) from continuous_id.neg),
      hU.support hb hk id,hQ] with h hh hreg h₁ h₂ h₃ h₄ h₅ h₆ h₇
    unfold acts
    rw [t_eq h,hT h,v_eq h,hV' h]
    exact ⟨hreg,integral_action hh h₁ h₂ hw'.continuous hkw h₃,
      integral_action hh h₄ h₅ hw'.continuous hkw h₆,h₇⟩
  obtain ⟨_,_,hs⟩ := uniform_cost_of_paths (fun i h _ => acts i h)
    (fun σ => ⟨0,(path σ).1.mono fun _ h _ _ => h⟩)
  refine ⟨hs,?_,?_⟩
  · apply uniform_cost_of_paths (fun i h C => ‖integralOp (T i) h‖ ≤ C)
    intro σ
    obtain ⟨c,_,hc⟩ := (path σ).2.1
    exact ⟨c,hc.mono fun _ he _ hC => he.trans hC⟩
  intro ν hv hv'
  apply uniform_cost_of_paths (fun i h C =>
    ‖integralOp (V i) h - quantization F h (a i h)‖ ≤ C * h ^ ν)
  intro σ
  obtain ⟨c,_,hc⟩ := (path σ).2.2 ν hv hv'
  refine ⟨c,?_⟩
  filter_upwards [hc,self_mem_nhdsWithin] with h he hh C hC
  exact he.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (le_of_lt (show 0 < h from hh)) _))

#print axioms physical_short_family

/-- The level-set integral is itself an admissible smooth Fourier symbol
at each scale. The joint coefficient-value formula avoids differentiating
the moving energy curve. -/
theorem principal_pure {m n : Plane → ℝ} {b d : Symbol} {χ : ℝ → ℝ} {r R η : ℝ}
    (hw : Cutoffs b d χ r R η) (hm : ContDiff ℝ ∞ m) (hn : ContDiff ℝ ∞ n)
    (hp : ∀ x, 0 < m x) (hq : ∀ x, 0 < n x) : Pure (principal m n b d χ) := by
  obtain ⟨_,hw'⟩ := hw.window
  obtain ⟨K,hK,hz⟩ := hw.compact
  constructor
  · let g : Interfaces.Pair → P1S4Joint.Space := fun z => (((m z.1,n z.1),z.1),z.2)
    have hg : ContDiff ℝ ∞ g :=
      (((hm.comp contDiff_fst).prodMk (hn.comp contDiff_fst)).prodMk contDiff_fst).prodMk contDiff_snd
    change ContDiff ℝ ∞ (P1S4Joint.atValues b d χ ∘ g)
    apply contDiff_iff_contDiffAt.mpr
    intro z
    have hpos : g z ∈ P1S4Joint.positive := ⟨hp z.1,hq z.1⟩
    exact (P1S4Joint.smooth_values hw' hw.radius hw.bSmooth hw.dSmooth hw.χSmooth hpos).comp z
      hg.contDiffAt
  apply HasCompactSupport.of_support_subset_isCompact hK
  rintro ⟨x,ξ⟩ h
  by_contra h'
  exact h (hz m n x ξ h')

/-- No separate quantizer for the short-time principal term. The right
multiplier need only be continuous with compact support. -/
theorem quantizer_masked {Q : Quantizer} (q : StaticConstruction.Standard.Fixed.Left Q)
    {a : Symbol} (ha : Pure a) {h : ℝ} (hh : 0 < h)
    {L : Plane → ℂ} (hl : Continuous L) (hk : HasCompactSupport L) (f : Interfaces.State) :
    ∃ g : Interfaces.State, (∀ᵐ y ∂volume, g y = L y * f y) ∧
      quantization L h a f = Q h (lift a) g := by
  have hQ := quantize hh ha.smooth.continuous ha.compact hl hk
  have hact : Quantized a h L (quantization L h a) := by
    rw [quantization,dif_pos hQ]
    exact hQ.choose_spec
  obtain ⟨g,hg,he⟩ := hact f
  refine ⟨g,hg,?_⟩
  rw [quantizer_fixed q ha hh]
  apply Lp.ext
  filter_upwards [he,(ha.realizes hh).acts g] with x hx hy
  exact hx.trans (hy.trans (ha.pairs hh x g)).symm

/-- A single threshold for both media works simultaneously for every
admissible symbol pair, every multiplier and every input state. -/
theorem principal_same_quantizer {A : Set Medium} {G U : Set Arc.Coeff}
    {μ : Measure Plane} [IsProbabilityMeasure μ] {δ : ℝ}
    (s : Arc.FlightData A G U μ δ) {Q : Quantizer}
    (q : StaticConstruction.Standard.Fixed.Left Q) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v w : A, ∀ b d : Symbol, ∀ χ : ℝ → ℝ, ∀ r R η : ℝ,
      Cutoffs b d χ r R η → ∀ L : Plane → ℂ, Continuous L → HasCompactSupport L →
      let a := principal (smoothAt μ v.val.n h) (smoothAt μ w.val.n h) b d χ
      ∀ f : Interfaces.State, ∃ g : Interfaces.State, (∀ᵐ y ∂volume, g y = L y * f y) ∧
        quantization L h a f = Q h (lift a) g := by
  let smooth := fun (v : A) (h : ℝ) => ContDiff ℝ ∞ (smoothAt μ v.val.n h) ∧
    ∀ x, 0 < smoothAt μ v.val.n h x
  have path (σ : ℝ → A) : ∀ᶠ h in 𝓝[>] (0:ℝ), smooth (σ h) h := by
    obtain ⟨c,_,hc,_,hm⟩ := (s.smooth σ).1
    filter_upwards [hm] with h hh
    exact ⟨hh.1,fun x => hc.trans_le (hh.2 x).1⟩
  obtain ⟨_,_,hs⟩ := uniform_cost_of_paths (fun v h _ => smooth v h)
    (fun σ => ⟨0,(path σ).mono fun _ h _ _ => h⟩)
  filter_upwards [self_mem_nhdsWithin,hs] with h hh hm v w b d χ r R η hw L hl hk
  exact quantizer_masked q (principal_pure hw (hm v).1 (hm w).1 (hm v).2 (hm w).2) hh hl hk

#print axioms principal_same_quantizer

/-- One lower bound for the coarea denominator over the complete family,
including all states on the energy level selected by the cutoff supports. -/
theorem physical_jacobian_family {A : Set Medium} {G U : Set Arc.Coeff}
    {μ : Measure Plane} [IsProbabilityMeasure μ] {δ : ℝ}
    (s : Arc.FlightData A G U μ δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v w : A,
      let m := smoothAt μ v.val.n h
      let n := smoothAt μ w.val.n h
      ∀ b d : Symbol, ∀ χ : ℝ → ℝ, ∀ r R η : ℝ, Cutoffs b d χ r R η →
      ∀ x ζ, ∀ ξ ∈ ShortSymbol.common m n x ζ, b x ξ ≠ 0 → d x (ζ-ξ) ≠ 0 →
        2*(r*η)/D ≤ ShortSymbol.jac m n x ζ ξ := by
  let bounds := fun (v : A) (h C : ℝ) => ∀ x, 0 < smoothAt μ v.val.n h x ∧ smoothAt μ v.val.n h x ≤ C
  have path (σ : ℝ → A) : ∃ c : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C ≥ c, bounds (σ h) h C := by
    obtain ⟨c,B,hc,_,hm⟩ := (s.smooth σ).1
    refine ⟨B,?_⟩
    filter_upwards [hm] with h hh C hC x
    exact ⟨hc.trans_le (hh.2 x).1,(hh.2 x).2.trans hC⟩
  obtain ⟨D,hD,hs⟩ := uniform_cost_of_paths bounds path
  refine ⟨D,hD,?_⟩
  filter_upwards [hs] with h hp v w
  intro m n b d χ r R η hw x ζ ξ he hb hd
  obtain ⟨_,W⟩ := hw.window
  obtain ⟨h₁,_,h₂,h₃⟩ := W.annuli _ _ _ hb hd
  exact P1S4Coarea.positive (hp v x).1 (hp w x).1 (hp v x).2 (hp w x).2
    W.lower W.angle h₁ h₂ h₃ he

#print axioms physical_jacobian_family

end Helmholtz.Main.Evaluation
end
