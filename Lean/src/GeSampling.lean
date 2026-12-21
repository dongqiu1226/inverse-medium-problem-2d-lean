import GeEikonal

/-!
Appendix B.2, lines 2951–2987. Classification C.
All tables in the transport system are evaluated on the same ray
position in the original domain. The Eikonal premise is used without
assuming an eikonal equation for the distance.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

abbrev Positions := ℝ → Plane
abbrev Trajectory := ℝ → Positions

def sample (Φ : PhaseJet) (x : Positions) : Rows := fun i u z => Φ i (x u) z
def sampleA (Φ : PhaseJet) (x : Positions) : Rows := fun i u z => deriv (Φ i (x u)) z
def sampleG (Φ : PhaseJet) (x : Positions) : VRows := fun l i u z => dx Φ l i (x u) z
def sampleT (Φ : PhaseJet) (x : Positions) : VRows := fun l i u z => turn Φ l i (x u) z
def sampleH (Φ : PhaseJet) (x : Positions) : HRows := fun l k i u z => hes Φ l k i (x u) z
def sampleM (μ : MetricJet) (x : Positions) : ScalarRows := fun i u => (μ i (x u) : ℂ)
def sampleB (μ : MetricJet) (x : Positions) (l : Fin 2) : ScalarRows :=
  fun i u => half μ l i (x u)
def atSource (Φ : PhaseJet) (z : Plane) : BaseGradient := fun l i => dx Φ l i z

def Inside (x : Positions) := ∀ᶠ u in 𝓝 (0:ℝ), x u ∈ U

def DifferentialData (J : ℕ) (μ : MetricJet) (Φ : PhaseJet) : Prop :=
  ∀ i ≤ J, ∀ x ∈ U, DifferentiableAt ℝ (μ i) x ∧
    ∀ θ l, DifferentiableAt ℝ (fun y => dx Φ l i y θ) x ∧ DifferentiableAt ℝ (dx Φ l i x) θ

variable {J : ℕ} {μ : MetricJet} {Φ : PhaseJet} {x : Positions} {z : Plane}

theorem sampled_square (he : Eikonal μ Φ J) (hx : Inside x) (θ : ℝ) :
    equalRows J θ (plain (sampleM μ x)) (productRows (sampleG Φ x) (sampleG Φ x)) := by
  intro i hi
  filter_upwards [hx] with u hu
  filter_upwards with α
  rw [pair_expand]
  exact (he i hi (x u) hu α).symm

theorem sampled_space (he : Eikonal μ Φ J) (hd : DifferentialData J μ Φ)
    (hx : Inside x) (θ : ℝ) (l : Fin 2) :
    equalRows J θ (plain (sampleB μ x l)) (productRows (sampleH Φ x l) (sampleG Φ x)) := by
  intro i hi
  filter_upwards [hx] with u hu
  filter_upwards with α
  rw [pair_expand]
  exact differentiate_space he hi hu α l (hd i hi _ hu).1
    (fun k j hj => ((hd j (hj.trans hi) _ hu).2 α k).1)

theorem sampled_turn (he : Eikonal μ Φ J) (hd : DifferentialData J μ Φ)
    (hx : Inside x) (θ : ℝ) :
    equalRows J θ (fun _ _ _ => 0) (productRows (sampleT Φ x) (sampleG Φ x)) := by
  intro i hi
  filter_upwards [hx] with u hu
  filter_upwards with α
  rw [pair_expand]
  exact differentiate_turn he hi hu α
    (fun k j hj => ((hd j (hj.trans hi) _ hu).2 α k).2)

theorem sample_flat (hb : base_phase Φ) (hx : Inside x) (θ : ℝ) :
    ∀ l i, sampleH Φ x l i 0 0 θ = 0 := by
  intro l i
  have hx₀ := Filter.Eventually.self_of_nhds (show ∀ᶠ u in 𝓝 (0:ℝ), x u ∈ U from hx)
  have h : HasFDerivAt (fun y => dx Φ i 0 y θ) (0 : Plane →L[ℝ] ℂ) (x 0) := by
    have hc : HasFDerivAt (fun _ : Plane => (direction θ i : ℂ))
        (0 : Plane →L[ℝ] ℂ) (x 0) := hasFDerivAt_const _ _
    apply hc.congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hx₀] with y hy
    exact hb.deriv_basis hy θ i
  rw [sampleH,hes,h.fderiv]
  rfl

theorem sample_fixed (h : ∀ᶠ u in 𝓝 (0:ℝ), x u = z) (θ : ℝ) (J : ℕ) (Φ : PhaseJet) :
    equalRows J θ (sample Φ x) (frozenRows Φ z 0) ∧
    equalRows J θ (sampleA Φ x) (frozenRows Φ z 1) ∧
    fixedGradient J θ (sampleG Φ x) (atSource Φ z) := by
  refine ⟨?_,?_,?_⟩
  · intro i _
    filter_upwards [h] with u hu
    filter_upwards with α
    simp [sample,frozenRows,inAngle,hu]
  · intro i _
    filter_upwards [h] with u hu
    filter_upwards with α
    simp [sampleA,frozenRows,inAngle,hu,iteratedDeriv_one]
  · intro l i _
    filter_upwards [h] with u hu
    filter_upwards with α
    simp [sampleG,inAngle,hu,atSource]

theorem source_wave (hb : base_phase Φ) (hz : z ∈ U) :
    atSource Φ z 0 0 = ca ∧ atSource Φ z 1 0 = sa := by
  constructor
  · funext θ
    rw [atSource,dx,hb.deriv_basis hz]
    simp [ca,direction]
  · funext θ
    rw [atSource,dx,hb.deriv_basis hz]
    simp [sa,direction]

#print axioms sampled_square
#print axioms sampled_space
#print axioms sampled_turn
#print axioms sample_flat
#print axioms sample_fixed
#print axioms source_wave
end Helmholtz.Concentration.BTwo.Ge
end
