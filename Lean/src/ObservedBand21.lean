import JointFamily
import SharedDensity

/-! Measured version of the continuation estimate. Both the density
and the Fourier estimate are uniform in the individual representatives. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Direct.Comparison Helmholtz.Direct.Interpolation
open Helmholtz.HourD Helmholtz.WFA2
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
open Helmholtz.Nontrapping.ShellGain.Arc (stencilLaw law_unit)
open Helmholtz.Nontrapping (mediumProfile negativeNorm)
open Helmholtz.Continuation (FourierBallBound halfBall bandMean)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Data (mismatch)
open Helmholtz2D.Radius (radius)
namespace Helmholtz.Main.SectionThree
open Helmholtz.Concentration.Shortening.Rounding.Evolution (SurfaceTheorem SignedCollar)
open Helmholtz.Concentration.Shortening.Rounding.Trace (SmoothComposition)
open Helmholtz.Nontrapping.ShellGain
variable {Y : Profile} {S : Set Data.Medium} {a b M K₀ α : ℝ}
set_option maxHeartbeats 2400000

def MeasuredContinuation (S : Set Data.Medium) (α K₀ : ℝ) : Prop :=
  ∃ C₀ C c J D d r : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < c ∧ 1 < J ∧ 0 < D ∧ 0 < d ∧ 0 < r ∧
    ∀ K : ℝ, K₀ ≤ K → ∀ m ∈ S, ∀ n ∈ S, ∀ G H : Data.Forward,
    ForwardProblem {m} G → ForwardProblem {n} H →
    ∀ κ δ : ℝ, 0 < κ → κ ≤ α*K → 0 < δ →
    Data.maximum (observedError G H m n) (Icc κ K) ≤ δ →
      FourierBallBound (halfBall (mediumProfile m n)) K δ
        (negativeNorm (mediumProfile m n)) C₀ C c ∧
      (J*K ≤ radius K δ →
        halfBall (mediumProfile m n) (2*d*radius K δ) ≤ D*Real.exp (-r*radius K δ))

theorem measured_continuation (c : ClassicalFacts Y) (hα : α < 1) (hK₀ : 0 < K₀)
    (reg : ∀ m ∈ S, ContDiff ℝ 1 m.n) (h : SeparateBand S α K₀) :
    MeasuredContinuation S α K₀ := by
  obtain ⟨C₀,C,c',J,D,d,r,h₀,hC,hc,hJ,hD,hd,hr,H⟩ := h
  refine ⟨C₀,C,c',J,D,d,r,h₀,hC,hc,hJ,hD,hd,hr,?_⟩
  intro K hK m hm n hn G F g f κ δ hk hl hδ ho
  obtain ⟨ball,tail⟩ := H K hK m hm n hn G F g f
  have he := (moving_mean c g f (reg _ hm) (reg _ hn) hk hl
    (mul_lt_of_lt_one_left (hK₀.trans_le hK) hα)).trans ho
  refine ⟨?_,tail κ δ hk hl hδ ho⟩
  intro N hN
  exact (ball N hN).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le) le_rfl) hC.le)

def FrequencyData (S : Set Data.Medium) (a b : ℝ) : Prop :=
  ∃ D T : ℝ, 0 < D ∧ 0 < T ∧ FullLift (limits S a b) D T ∧
    ∀ α K₀ : ℝ, 0 < α → α < 1 → 0 < K₀ →
      MeasuredContinuation S α K₀ ∧ ∃ B d : ℝ, 0 < B ∧ 0 < d ∧
      ∀ K : ℝ, K₀ ≤ K → ∀ N : ℕ, 1 ≤ N → 16*K ≤ (N:ℝ) →
      ∀ k ∈ Icc (α*K) K, ∀ n ∈ S,
      ∀ (z : Direct.Comparison.Field) (V : ℂ → Direct.Comparison.Field),
        EntireFamily n.n z D T V →
      ∃ g : CircleL2, ‖g‖ ≤ B*Real.exp (B*penalty K N)*diskNorm 7 z ∧
        ∀ (R' : Operators) (U : Set Medium) (L : ℝ), PhysicalCuts R' U L →
        n.n ∈ U → 17/16 < L →
        WeakTwo (17/16) (V k-(R'.V n.n k g : Data.Plane → ℂ))
          (B*Real.exp (-d*(N:ℝ))*diskNorm 7 z)

theorem frequency_data (shortening : SurfaceTheorem) (tube : SignedCollar)
    (composition : SmoothComposition) (c : ClassicalFacts Y)
    (ha : 0 < a) (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, FullC11 M u ∨ PlaneH52 M u)
    (hn : ∀ m ∈ limits S a b, Helmholtz.Concentration.Shortening.Rounding.Coarse.Nontrapping m) :
    FrequencyData S a b := by
  obtain ⟨D,T,hD,hT,hL,bands⟩ := simultaneous_density shortening tube composition c ha hb hM hp hn
  have o : CoreOptics :=
    ⟨Helmholtz.Concentration.Shortening.Rounding.Coarse.Peano.linearPeano,
      shortening,tube,composition⟩
  have prior : ∀ u ∈ S, C11 M u ∨ Sobolev (5/2) M u := fun u hu =>
    (hp u hu).imp (fun p => (prior_c11 hM).mpr p.to_prior) (prior_h52 hM).mpr
  obtain ⟨_,_,reg,_⟩ := SectionTwo.joint_modulus o hM prior
  refine ⟨D,T,hD,hT,hL,?_⟩
  intro α K₀ hα hu hk
  obtain ⟨sep,h⟩ := bands α K₀ hα hu hk
  exact ⟨measured_continuation c hu hk reg sep,h⟩

#print axioms frequency_data
end Helmholtz.Main.SectionThree
end
