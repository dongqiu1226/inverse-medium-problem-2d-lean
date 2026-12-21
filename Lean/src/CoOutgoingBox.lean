import CoGraphOscillation
import ScOutgoingPhase

/-! Paper Lemma 4.3. A single graph includes both the limiting scale zero
and the closed outgoing cone. The amplitude will have support in the
strict cone. For the incoming ray the sign changes in both locations. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal ComplexConjugate ContDiff
namespace Helmholtz.Paper.Window
open Helmholtz.Concentration Helmholtz.Paper.WKB
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

abbrev RayParam := ℝ × ℝ × Plane × Plane

def height (p : RayParam) := p.1
def energyAt (p : RayParam) := p.2.1
def viewer (p : RayParam) := p.2.2.1
def momentum (p : RayParam) := p.2.2.2

def rayParams (R B a b : ℝ) : Set RayParam :=
  Icc 0 1 ×ˢ Icc a b ×ˢ closedBall (0:Plane) R ×ˢ closedBall (0:Plane) B

def rayGraph (R r B a b σ : ℝ) : Set (RayParam × Plane) :=
  (rayParams R B a b ×ˢ closedBall (0:Plane) B) ∩
    {z | r ≤ ‖z.2‖ ∧ 0 ≤ σ * inner ℝ z.2 (momentum z.1)}

def sourceCone (r B σ : ℝ) (η : Plane) :=
  {y : Plane | r < ‖y‖ ∧ ‖y‖ < B ∧ 0 < σ * inner ℝ y η}

def radialPhase (σ : ℝ) (p : RayParam) : Plane → ℝ :=
  freePhase σ (energyAt p) (viewer p) (momentum p)

def coneSymbol (r B σ : ℝ) (u : Plane × Plane → ℂ) :=
  ContDiff ℝ ∞ u ∧ ∀ z ∈ tsupport u, ‖z.2‖ ≤ B ∧ z.1 ∈ sourceCone r B σ z.2

variable {R r B a b σ : ℝ}

theorem graph_compact (R r B a b σ : ℝ) : IsCompact (rayGraph R r B a b σ) := by
  have hk : IsCompact (rayParams R B a b) :=
    isCompact_Icc.prod (isCompact_Icc.prod ((isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _)))
  apply (hk.prod (isCompact_closedBall _ _)).inter_right
  have hη : Continuous (fun z : RayParam × Plane ↦ momentum z.1) := by
    unfold momentum
    fun_prop
  have hdot : Continuous (fun z : RayParam × Plane ↦ σ * inner ℝ z.2 (momentum z.1)) :=
    continuous_const.mul (continuous_snd.inner hη)
  exact (isClosed_le continuous_const (continuous_snd.norm : Continuous
    (fun z : RayParam × Plane ↦ ‖z.2‖))).inter (isClosed_le continuous_const hdot)

theorem cone_open (r B σ : ℝ) (η : Plane) : IsOpen (sourceCone r B σ η) :=
  by
    have hdot : Continuous (fun y : Plane ↦ σ * inner ℝ y η) :=
      continuous_const.mul (continuous_id.inner (continuous_const (y := η)))
    exact (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const hdot))

theorem cone_graph {p : RayParam} (hp : p ∈ rayParams R B a b)
    {y : Plane} (hy : y ∈ sourceCone r B σ (momentum p)) :
    (p,y) ∈ rayGraph R r B a b σ :=
  ⟨⟨hp,by simpa using hy.2.1.le⟩,hy.1.le,hy.2.2.le⟩

theorem viewer_ne (hs : R < r) {z : RayParam × Plane}
    (hz : z ∈ rayGraph R r B a b σ) : z.2 - viewer z.1 ≠ 0 := by
  have hx : ‖viewer z.1‖ ≤ R := by simpa [viewer] using hz.1.1.2.2.1
  have hy : r ≤ ‖z.2‖ := hz.2.1
  intro h
  rw [sub_eq_zero.mp h] at hy
  linarith

theorem viewer_smooth (hs : R < r) (ha : 0 < a) {z : RayParam × Plane}
    (hz : z ∈ rayGraph R r B a b σ) :
    ContDiffAt ℝ ∞ (fun w : RayParam × Plane ↦
      Real.sqrt (energyAt w.1) * ‖w.2-viewer w.1‖) z := by
  have h₁ : ContDiffAt ℝ ∞ (fun w : RayParam × Plane ↦ energyAt w.1) z := by
    unfold energyAt; fun_prop
  have h₂ : ContDiffAt ℝ ∞ (fun w : RayParam × Plane ↦ w.2-viewer w.1) z := by
    unfold viewer; fun_prop
  exact (h₁.sqrt (ha.trans_le hz.1.1.2.1.1).ne').mul (h₂.norm ℝ (viewer_ne hs hz))

theorem ray_smooth (hs : R < r) (ha : 0 < a) :
    smoothOnGraph (rayGraph R r B a b σ) (radialPhase σ) := by
  intro z hz
  have h₁ := viewer_smooth hs ha hz
  have h₂ : ContDiffAt ℝ ∞
      (fun w : RayParam × Plane ↦ inner ℝ w.2 (momentum w.1)) z := by
    have hη : ContDiffAt ℝ ∞ (fun w : RayParam × Plane ↦ momentum w.1) z := by
      unfold momentum
      fun_prop
    exact contDiffAt_snd.inner ℝ hη
  unfold radialPhase freePhase Function.uncurry
  simp only [mul_assoc]
  exact h₂.add (contDiffAt_const.mul h₁)

#print axioms graph_compact
#print axioms cone_open
#print axioms cone_graph
#print axioms viewer_ne
#print axioms viewer_smooth
#print axioms ray_smooth
end Helmholtz.Paper.Window
end
