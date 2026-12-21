import FinishCrossStatic
import FinishCrossAnnulus
import FinishCrossMain
import FinishAAnalytical
import FinishAPropagation
import FinishADiskFamily
import NextD1Kernel
import NextD1Motion

/-! Class C. Main text 800–806, 909–917, 1211–1220.
Choose the smoothed Hamilton flow once, before the phase cutoffs and
the separation test. Realize both time estimates on a common disk with
the same smoothing law and physical resolvents. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
open Helmholtz.Data (Medium)
open Helmholtz.HourD (CoreOptics Operators ClassicalFacts BesselNormalization limits)
open Helmholtz.StaticConstruction.Standard
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.Paper.Window (HankelProfile)
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

namespace Helmholtz.Main.Evaluation
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (Pair Kernel Op Cutoff Smoothing LimitUniqueness Trajectory PropagationInput)
open Helmholtz.P1S4Resolvent (operator)
open Helmholtz.Nontrapping.ShellGain.Arc (motion_of_smooth)

theorem lemma_4_2_general {Q : Quantizer} (o : CoreOptics)
    (ordinary : Fixed.Euclidean.Rules Q) (e : Interior)
    {m : ℝ → Plane → ℝ} (hs : Smoothing m) (hu : LimitUniqueness m) :
    ∃ Ψ : ℝ → ℝ → Interfaces.Pair → Interfaces.Pair,
      (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z)) ∧
      ∀ (b d : Interfaces.Kernel) (B D : ℝ → Op), Cutoff b B → Cutoff d D →
      ∀ χ : ℝ → ℝ, Profile χ → ∀ S : Set Interfaces.Pair, IsCompact S →
      ∀ T ε : ℝ, 0 < T → 0 < ε →
      ∃ U W, PropagationInput m Ψ (operator m χ) U W b d B D χ S T ε := by
  obtain ⟨R,hp,hz,hf,ht,hl⟩ := ordinary.reduce
  obtain ⟨motion⟩ := motion_of_smooth o.peano hs hu
  refine ⟨motion.flow,motion.solves,?_⟩
  intro b d B D hb hd χ H S hS T ε hT he
  exact lemma_4_2 (Fixed.rules hp hz hf ht hl) e hs hu motion.flow motion.solves
    hb hd H hS hT he

#print axioms lemma_4_2_general
end Helmholtz.Main.Evaluation

namespace Helmholtz.Nontrapping.ShellGain.Arc
open Helmholtz.Main (analytical prior_c11 prior_h52 RealC11 PlaneH52 escapes_of_limits)
open Helmholtz.Main.Evaluation
open Helmholtz.Interfaces (TimeInput Pair)
open Helmholtz.Paper.SmoothRows (smoothAt)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (Nontrapping)

def LocalClocks (S : Set Medium) (D : Operators) (S₀ : ℝ) :=
  ∀ R : ℝ, 0 < R → 2*R < S₀ → ∀ χ : ℝ → ℝ, Profile χ → ∀ r : ℝ,
    ∃ (a b T : ℝ) (η «ω» : ℝ → ℝ), 0 < T ∧ r ≤ T ∧ a < b ∧ Energy χ a b ∧
      Profile η ∧ (∀ t ∈ tsupport χ, η t = 1) ∧ Clock «ω» (T+2) ∧
      (∀ t, |t| ≤ T → «ω» t = 1) ∧ (∀ t, 2*T ≤ |t| → «ω» t = 0) ∧
      (∀ σ : ℝ → S, Actual D R a b (movingAt stencilLaw σ) η χ ∧
        ∀ Z : Set Interfaces.Pair, IsCompact Z →
          TimeInput χ (localDensity D R (movingAt stencilLaw σ))
            (evolution R (movingAt stencilLaw σ) η χ) (Icc (a^2) (b^2)) Z T) ∧
      ∀ (j : ℕ) (M : ℝ), ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v : S,
        RealOrder D R a b (smoothAt stencilLaw v.val.n h) η χ «ω» j M h C

theorem lemmas_4_3_and_4_8 {Q : Quantizer} {Y : Radial.Profile}
    (o : CoreOptics) (c : ClassicalFacts Y) (hj : BesselNormalization Y)
    (ordinary : Fixed.Euclidean.Rules Q) (e : Interior) (q : Homogeneous)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP Y) (spec : PositiveSpectralTheorem)
    (hankel : ∃ f, HankelProfile 1 (Y 0) f)
    {S : Set Medium} {l u M S₀ : ℝ} (hl : 0 < l) (hM : 0 ≤ M) (hr : 5 ≤ S₀)
    (hb : ∀ n ∈ S, ∀ x, l ≤ n.n x ∧ n.n x ≤ u)
    (hn : ∀ m ∈ limits S l u, Nontrapping m)
    (hs : (∀ n ∈ S, RealC11 M n) ∨ (∀ n ∈ S, PlaneH52 M n)) :
    ∃ (D : Operators) (U : Set Coeff) (b L K : ℝ),
      Experiment S (limits S l u) U stencilLaw Y D l b L S₀ K 1 (min l 1/2) ∧
      LocalClocks S D S₀ ∧ PaperLongFamily S (limits S l u) stencilLaw D l b S₀ := by
  obtain ⟨R,hp,hz,hf,ht,hw⟩ := ordinary.reduce
  have ac := analytical hp hz hf ht hw speed lap spec hankel
  have he := escapes_of_limits hb hn
  have build : HasExperiment S stencilLaw Y l u S₀ 1 := by
    rcases hs with h|h
    · exact experiment_c11 o.expand c hj ac seed_kernel hl hb he hr zero_lt_one hM
        (fun v hv => (prior_c11 hM).mpr (h v hv))
    exact experiment_sobolev o.expand c hj ac seed_kernel hl hb he hr zero_lt_one hM
      (fun v hv => (prior_h52 hM).mpr (h v hv))
  obtain ⟨U,D,b,L,K,E⟩ := build
  refine ⟨D,U,b,L,K,E,?_,E.lemma_4_8_paper e q⟩
  intro R hR hS χ H r
  obtain ⟨a,b,T,η,«ω»,hT,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ :=
    E.lemma_4_3_kernel e q H r hR hS
  exact ⟨a,b,T,η,«ω»,hT,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,
    all_real_orders (fun v : S => fun h => smoothAt stencilLaw v.val.n h) h₁₀⟩

#print axioms lemmas_4_3_and_4_8
end Helmholtz.Nontrapping.ShellGain.Arc
end
