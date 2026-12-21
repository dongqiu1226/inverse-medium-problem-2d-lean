import FinishCrossPropagation
import FinishAMass

/-! Class C. One physical observation system for Lemmas 4.3 and
4.5–4.8 (main.tex 909–917 and 1042–1220). Use either real family
hypothesis from (class) and arbitrary compact sets of nonzero momenta.
The same disk and the same resolvents also give the uniform row bound. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Measured
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators limits CoreOptics ClassicalFacts BesselNormalization)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Concentration.Virial (convergesC1)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (Nontrapping)
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
open Helmholtz.StaticConstruction.Standard
open Helmholtz.Paper.Window (HankelProfile)
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.Main.Evaluation (Interior Homogeneous all_real_orders)
open Helmholtz.Main (RealC11 PlaneH52 prior_h52 prior_c11 escapes_of_limits)
open Helmholtz.Paper.SmoothRows (smoothAt)
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2400

theorem common_observation {A : Set Medium} {l u M : ℝ} {Y : Radial.Profile}
    {Q : Quantizer} (o : CoreOptics) (c : ClassicalFacts Y)
    (hj : BesselNormalization Y) (two : TwoOrders Y)
    (ordinary : Fixed.Euclidean.Rules Q) (e : Interior) (q : Homogeneous)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP Y) (spec : PositiveSpectralTheorem)
    (hankel : ∃ F, HankelProfile 1 (Y 0) F)
    (hl : 0 < l) (hu : ∀ n ∈ A, ∀ x, l ≤ n.n x ∧ n.n x ≤ u)
    (hn : ∀ m ∈ limits A l u, Nontrapping m) (hM : 0 ≤ M)
    (hp : (∀ n ∈ A, RealC11 M n) ∨ (∀ n ∈ A, PlaneH52 M n))
    {Z : Set Phase} (hk : IsCompact Z) (hz : ∀ z ∈ Z, z.2 ≠ 0) :
    ∃ (S : ℝ) (D : Operators) (V : ℝ), 5 ≤ S ∧ (∀ z ∈ Z, ‖z.1‖+2 ≤ S) ∧
      (∃ (U : Set Arc.Coeff) (J K : ℝ),
        Arc.Experiment A (limits A l u) U Arc.stencilLaw Y D l V J S K 1 (min l 1/2)) ∧
      Arc.LocalClocks A D S ∧ Arc.FullDiskRows D Arc.stencilLaw A ∧
      ComplexGram.PrescribedBand A Z D S ∧
      Arc.PaperLongFamily A (limits A l u) Arc.stencilLaw D l V S ∧
      ∀ w : Arc.Coeff, ContDiff ℝ 1 w →
        (∃ v : ℕ → Medium, (∀ i, v i ∈ A) ∧ convergesC1 (fun i => (v i).n) w) →
        ∀ (a b : ℝ) (χ : ℝ → ℝ), TimeGap.Energy χ a b →
          PaperAt D Arc.stencilLaw A w Z χ S a b := by
  have prior : (∀ n ∈ A, C11 M n) ∨ (∀ n ∈ A, Sobolev (5/2) M n) :=
    hp.imp (fun h n hn => (prior_c11 hM).mpr (h n hn))
      (fun h n hn => (prior_h52 hM).mpr (h n hn))
  have mixed : ∀ n ∈ A, Sobolev (5/2) M n ∨ C11 M n := by
    intro n h
    exact prior.elim (fun f => Or.inr (f n h)) (fun f => Or.inl (f n h))
  obtain ⟨R,p,z,f,t,lo⟩ := ordinary.reduce
  obtain ⟨S,D,V,hs,hZ,⟨U,J,K,E⟩,gram,long,test⟩ :=
    lemmas_4_6_to_8 e q o c hj p z f t lo speed lap spec hankel hl hu
      (escapes_of_limits hu hn) hM hM mixed hk hz
  refine ⟨S,D,V,hs,hZ,⟨U,J,K,E⟩,?_,?_,gram,long,test⟩
  · intro R hR hS χ H r
    obtain ⟨a,b,T,η,«ω»,hT,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ :=
      E.lemma_4_3_kernel e q H r hR hS
    exact ⟨a,b,T,η,«ω»,hT,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,
      all_real_orders (fun v : A => fun h => smoothAt Arc.stencilLaw v.val.n h) h₁₀⟩
  rcases prior with hip|hip
  · obtain ⟨B,hB,hb⟩ := Elliptic.c11_coefficients hl hu hM hip
    exact E.full_disk two hB.le (Arc.lipschitz_prior E.flight.unit hb)
  exact E.full_disk two ((zero_le_one.trans E.co.cap).trans (le_max_left _ _))
    (E.co.sobolev_prior E.flight.unit hM hip)

#print axioms common_observation
end Helmholtz.Nontrapping.ShellGain.Measured
end
