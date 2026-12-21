import Map21

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical
open Helmholtz.Data (Medium Plane)
open Helmholtz.HourD.Flight
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Interfaces (Trajectory Pair)
open Helmholtz.Paper.SmoothRows (smoothAt rho)
open Helmholtz.Paper.SmoothFamily (signed_converges mollify_zero signed_smooth)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (mollify_exterior)
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Main.Evaluation (orbit)
namespace Helmholtz.Nontrapping.ShellGain.Arc
set_option maxHeartbeats 1800000
variable {A : Set Medium} {G U : Set Coeff} {μ : Measure Plane} [IsProbabilityMeasure μ]
  {δ : ℝ}



/-- Compact initial data and both signs of time. The initial phase point
is allowed to vary in the supremum. -/
def ConvergesOnCylinders (a : ℕ → Coeff) (m : Coeff) :=
  ∀ Z : Set Pair, IsCompact Z → ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in atTop, ∀ z ∈ Z, ∀ t : ℝ, |t| ≤ T →
      ‖orbit (a i) t z - orbit m t z‖ ≤ ε

theorem on_cylinders {m : Coeff} (hm : CompleteFlow m) (hdm : ContDiff ℝ 1 m)
    {a : ℕ → Coeff} (hc : convergesC1 a m) (hd : ∀ i, ContDiff ℝ 1 (a i))
    (hs : ∀ᶠ i in atTop, ∀ z : Pair, Trajectory (a i) z (fun t => orbit (a i) t z)) :
    ConvergesOnCylinders a m := by
  intro Z hk T ht ε he
  by_contra hn
  obtain ⟨r,hr,hr'⟩ := exists_seq_forall_of_frequently
    ((Filter.not_eventually.mp hn).and_eventually hs)
  have bad := fun i => (hr' i).1
  push Not at bad
  choose z hz t hT hbad using bad
  obtain ⟨x,_,φ,hφ,hx⟩ := hk.tendsto_subseq hz
  have hrφ := hr.comp hφ.tendsto_atTop
  have hc' : convergesC1 (a ∘ (r ∘ φ)) m :=
    fun δ hδ => hrφ.eventually (hc δ hδ)
  have hc₀ : convergesC1 (fun _ => m) m := by
    intro δ hδ
    exact Eventually.of_forall fun n y => by simp [hδ.le]
  have u := converging_orbits hm hc' (fun i => hd (r (φ i))) hx
    (fun i => (hr' (φ i)).2 _)
  have v := converging_orbits hm hc₀ (fun _ => hdm) hx
    (fun _ => orbit_trajectory (trajectory_unique hm _).exists)
  obtain ⟨i,hi,hj⟩ := ((u T ht _ (half_pos he)).and (v T ht _ (half_pos he))).exists
  apply (hbad (φ i)).not_ge
  exact (norm_sub_le_norm_sub_add_norm_sub _ (orbit m (t (φ i)) x) _).trans
    ((add_le_add (hi _ (hT _)) (by rw [norm_sub_rev]; exact hj _ (hT _))).trans
      (add_halves ε).le)

/-- One subsequence for the two media, all time bounds and every
compact set of initial data. No selection of a limiting trajectory
is needed from the caller. -/
def JointLimits (A : Set Medium) (G : Set Coeff) (μ : Measure Plane) :=
  (∀ m ∈ G, ∀ z : Pair, ∃! u, Trajectory m z u) ∧
  ∀ v : ℕ → A, ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] 0) →
    ∃ (φ : ℕ → ℕ) (m : Coeff), StrictMono φ ∧ m ∈ G ∧
      let a := fun i => (v (φ i)).val.n
      let b := fun i => smoothAt μ (a i) (r (φ i))
      convergesC1 a m ∧ convergesC1 b m ∧ ConvergesOnCylinders a m ∧ ConvergesOnCylinders b m

theorem FlightData.joint_limits (s : FlightData A G U μ δ) : JointLimits A G μ := by
  refine ⟨fun m hm => trajectory_unique (s.complete _ hm),?_⟩
  intro v r hr
  obtain ⟨φ,m,hφ,hm,ha,hb⟩ := s.paired_limits v hr
  obtain ⟨_,hd⟩ := s.first
  have h₀ := (hd m hm).1.cd
  have h₁ (i : ℕ) : (v (φ i)).val.n ∈ G := s.contains ⟨_,(v (φ i)).property,rfl⟩
  refine ⟨φ,m,hφ,hm,ha,hb,on_cylinders (s.complete m hm) h₀ ha
    (fun i => (hd _ (h₁ i)).1.cd) ?_,on_cylinders (s.complete m hm) h₀ hb
      (fun i => signed_smooth (hd _ (h₁ i)).1 μ _) ?_⟩
  · exact Eventually.of_forall fun i z =>
      orbit_trajectory (trajectory_unique (s.complete _ (h₁ i)) z).exists
  exact ((hr.comp hφ.tendsto_atTop).eventually s.orbits).mono fun i hi => hi _

#print axioms FlightData.joint_limits
end Helmholtz.Nontrapping.ShellGain.Arc

namespace Helmholtz.Main
open Helmholtz.Data
open Helmholtz.StaticConstruction.Standard
open Helmholtz.Nontrapping.PhysicalPrior
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

theorem JointFamily.limit_rays {Y : Radial.Profile} {F : Forward} {Q : Quantizer}
    {A : Set Medium} {l u M : ℝ} {Z : Set Phase} (h : JointFamily Y F Q A l u M Z) :
    Arc.JointLimits A (HourD.limits A l u) Arc.stencilLaw := by
  obtain ⟨_,_,_,_,_,_,⟨_,_,_,E⟩,_⟩ := h
  exact E.flight.joint_limits

#print axioms JointFamily.limit_rays
end Helmholtz.Main
end
