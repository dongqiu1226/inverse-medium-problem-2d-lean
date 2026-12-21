import FinishDLongGraph

/-! Lemma 4.8, common choices. The clock, angular aperture and
spatial plateau are fixed before the output patches. The sum
of the paired symbols is strictly positive on the closed shell. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set Filter MeasureTheory LongChain
open scoped Topology Real ContDiff
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Concentration.Shortening.Rounding (Positive)
open Helmholtz.Concentration.Virial (C1Close)

variable {l u τ T s : ℝ} {χ «ω» : ℝ → ℝ} {N : ℕ} {B : Fin N → Symbol}

def Bright (χ : ℝ → ℝ) (l u : ℝ) :=
  ∀ ζ ∈ tsupport target, ∀ m ∈ Icc l u,
    ∀ᶠ E in 𝓝 (‖(1/2:ℝ) • ζ‖^2/m), χ E = 1

theorem bright_cut (hl : 0 < l) (hu : l ≤ u) :
    ∃ χ, BandLight χ l u ∧ Bright χ l u := by
  have hp := hl.trans_le hu
  let x := (1/4:ℝ)^2/u
  let y := 4/l
  have hx : 0 < x := by unfold x; positivity
  have hi : x ≤ y := div_le_div₀ (by norm_num) (by norm_num) hl hu
  obtain ⟨χ,hχ⟩ := range_cut (half_pos hx) (show x/2 ≤ y+1 by linarith)
  have one (z : Plane × Plane) (hz : z ∈ shellRegion target) (m : ℝ) (hm : m ∈ Icc l u) :
      ∀ᶠ E in 𝓝 (‖(1/2:ℝ) • z.2‖^2/m), χ E = 1 := by
    have h : ‖(1/2:ℝ) • z.2‖^2/m ∈ Icc x y :=
      by
        change ‖(seed z).2‖^2/m ∈ Icc x y
        exact seed_band (z:=seed z) hl hm ⟨z,hz,rfl⟩
    have hlo := (half_lt_self hx).trans_le h.1
    have hhi := h.2.trans_lt (lt_add_one y)
    filter_upwards [Ioo_mem_nhds hlo hhi] with E he
    exact hχ.one E (Ioo_subset_Icc_self he)
  refine ⟨χ,⟨⟨hχ.smooth,hχ.compact,fun t ht => hχ.pos t ht⟩,hχ.nn,hχ.le_one,?_⟩,?_⟩
  · intro z hz m hm
    exact zero_lt_one.trans_eq (one z hz m hm).self_of_nhds.symm
  intro ζ hζ m hm
  have hz : (0:Plane) ∈ Metric.closedBall (0:Plane) (3/2) := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_zero]
    norm_num
  exact one (0,ζ) ⟨hz,hζ⟩ m hm

theorem smooth_split (hω : TimeGap.Clock «ω» T) (ht : 0 < τ) :
    ∃ α, Early.Split «ω» α τ T ∧ ContDiff ℝ ∞ α ∧
      (∀ t, |t| ≤ τ → α t = 1) ∧ (∀ t, 2*τ ≤ |t| → α t = 0) := by
  let a : ContDiffBump (0:ℝ) := ⟨τ,2*τ,ht,by linarith⟩
  have h₁ (t : ℝ) (h : |t| ≤ τ) : a t = 1 :=
    a.one_of_mem_closedBall (by simpa [Real.dist_eq,Metric.mem_closedBall,a] using h)
  have h₂ (t : ℝ) (h : 2*τ ≤ |t|) : a t = 0 :=
    a.zero_of_le_dist (by simpa [Real.dist_eq,a] using h)
  refine ⟨a,⟨⟨hω,a.contDiff,fun t h => h₁ t h.le⟩,?_⟩,a.contDiff,h₁,h₂⟩
  intro t ht'
  by_contra! hz
  exact ht' (by simp [shortWeight,h₂ t hz.le])

theorem paper_mask {l : Plane → ℝ} (hl : plateau l (21/16) (23/16)) :
    HasCompactSupport l ∧ tsupport l ⊆ Metric.ball (0:Plane) (3/2) ∧
      ∀ x : Plane, ‖x‖ ≤ 5/4 → ∀ᶠ y in 𝓝 x, l y = 1 := by
  have hs : tsupport l ⊆ {x : Plane | ‖x‖ ≤ 23/16} := by
    apply closure_minimal _ (isClosed_le continuous_norm continuous_const)
    intro x hx
    exact le_of_not_gt (fun h => hx (hl.2.2.2.2 x h.le))
  refine ⟨plateau_compact hl,?_,?_⟩
  · intro x hx
    rw [Metric.mem_ball,dist_zero_right]
    exact (show ‖x‖ ≤ 23/16 from hs hx).trans_lt (by norm_num)
  intro x hx
  have ht : ‖x‖ < 21/16 := by linarith
  filter_upwards [(continuous_norm.tendsto x).eventually (gt_mem_nhds ht)] with y hy
  exact hl.2.2.2.1 y (le_of_lt hy)

def PositiveSum (B : Fin N → Symbol) :=
  ∀ x : Plane, ‖x‖ ≤ 3/2 → ∀ ζ ∈ tsupport target,
    0 < ∑ q : Fin N, B q x ((1/2:ℝ) • ζ) * B q x ((1/2:ℝ) • ζ)

theorem Incoming.positive_sum (H : Incoming B s) : PositiveSum B := by
  intro x hx ζ hζ
  have hp : (x,ζ) ∈ shellRegion target :=
    ⟨by simpa [Metric.mem_closedBall] using hx,hζ⟩
  obtain ⟨q,hq,hq'⟩ := H.covers _ hp
  refine Finset.sum_pos' (fun i _ => ?_) ⟨q,Finset.mem_univ _,?_⟩
  · exact mul_nonneg (H.nn _ _ _) (H.nn _ _ _)
  exact mul_pos hq hq'

theorem annulus_origin {r R : ℝ} {φ : Plane → ℝ} (hr : 0 < r)
    (hφ : SumAnnulus r R φ) : (0:Plane) ∉ tsupport φ := by
  have hm : tsupport φ ⊆ {x : Plane | r/4 ≤ ‖x‖} := by
    apply closure_minimal _ (isClosed_le continuous_const continuous_norm)
    intro x hx
    exact le_of_not_gt fun h => hx (hφ.small x h.le)
  intro h
  have ht : r/4 ≤ ‖(0:Plane)‖ := hm h
  rw [norm_zero] at ht
  linarith

/-- All choices precede the decay order and the nearby pair.
Each chart has its own reference escape function. The gain γ₀,
the annular symbol φ, the output family B and the L² bound are
common to every chart. -/
def LongFamily (S : Set Medium) (G : Set Coeff) (μ : Measure Plane)
    [IsProbabilityMeasure μ] (D : Operators) (c u S₀ : ℝ) :=
  ∃ (χ «ω» α : ℝ → ℝ) (l : Plane → ℝ) (a b T τ γ₀ C : ℝ) (M N : ℕ)
    (p : Plan S G μ c u 2 τ T (Late.strongRequirement T c u) χ M N),
    BandLight χ (c/2) (2*u) ∧ Bright χ (c/2) (2*u) ∧
    0 < a ∧ a < b ∧ 0 < T ∧ Nonempty (TimeGap.Band χ «ω» a b T) ∧
    0 < τ ∧ Early.Split «ω» α τ T ∧ ContDiff ℝ ∞ α ∧
    (∀ t, |t| ≤ τ → α t = 1) ∧ (∀ t, 2*τ ≤ |t| → α t = 0) ∧
    plateau l (21/16) (23/16) ∧
    (HasCompactSupport l ∧ tsupport l ⊆ Metric.ball (0:Plane) (3/2) ∧
      ∀ x : Plane, ‖x‖ ≤ 5/4 → ∀ᶠ y in 𝓝 x, l y = 1) ∧
    Incoming p.B p.s ∧ PositiveSum p.B ∧
    (∀ q x, x ∈ footprint (p.B q) → ‖x‖ < 2) ∧
    0 < p.δ ∧ 0 < γ₀ ∧ (∀ j, γ₀ ≤ p.gap j) ∧
    (∀ j, ∃ d : ℝ, 0 < d ∧ ∀ x : Plane, ‖x‖ ≤ 2 → Positive (p.z.w j) (p.gauge j) d x) ∧
    ContDiff ℝ ∞ p.φ ∧ HasCompactSupport p.φ ∧ (0:Plane) ∉ tsupport p.φ ∧
    SumAnnulus p.r p.u p.φ ∧ SymbolOf p.P (complexSymbol p.φ) ∧
    0 < C ∧ Late.OrderedFamily p D S₀ a b «ω» α l γ₀ C ∧
    ∀ k : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i : Subtype (nearClass S p.δ),
      let j := p.code i
      C1Close (leftAt μ i h) (p.z.w j) (p.z.item j).radius ∧
      C1Close (rightAt μ i h) (p.z.w j) (p.z.item j).radius ∧
      Values (leftAt μ i h) (rightAt μ i h) (c/2) (2*u) ∧
      Late.spectralStep p D S₀ a b «ω» α l γ₀ j i h C k

end Helmholtz.Nontrapping.ShellGain.Arc
end
