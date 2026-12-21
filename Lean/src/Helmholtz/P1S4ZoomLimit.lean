import Helmholtz.P1S4ScaledCoeff
import Helmholtz.P1S4Selection

/-! Lemma 4.4, C. Identify every rescaled C¹ limit with
a translated dilation of a C¹ limit of the original family.
The dilation is allowed to collapse to zero. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Selection
open Helmholtz.P1S4Flow
namespace Helmholtz.P1S4Local

variable {R D : ℝ} {m : ℝ → Plane → ℝ} {σ : ℕ → ℝ} {a : Plane → ℝ}

theorem limit_evaluation (hl : Limit m σ a) {x : Plane} {u : ℕ → Plane}
    (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => m (σ n) (u n)) atTop (𝓝 (a x)) := by
  obtain ⟨_,ha,_,hc⟩ := hl
  have hm := (ha.continuous.tendsto x).comp hu
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hu.eventually (closedBall_mem_nhds x zero_lt_one),
    hc _ (isCompact_closedBall x 1) (ε/2) (by positivity),
    Metric.tendsto_nhds.mp hm (ε/2) (by positivity)] with n hn h₁ h₂
  have h₃ := (le_add_of_nonneg_right (norm_nonneg _)).trans_lt (h₁ _ hn)
  rw [← Real.dist_eq] at h₃
  exact (dist_triangle _ (a (u n)) _).trans_lt
    ((add_lt_add h₃ h₂).trans_eq (add_halves ε))

theorem limit_zoom (hm : Smoothing m) (p : Track R D) (hl : Limit (medium m p) σ a) :
    ∃ (τ : ℕ → ℝ) (b : Plane → ℝ) (y : Plane) (L : ℝ),
      Limit m τ b ∧ 0 ≤ L ∧ a = zoom b y L := by
  let r := fun j => (p (σ j)).h (σ j)
  have hr : Tendsto r atTop (𝓝[>] 0) := (small_parameter p).comp hl.1
  obtain ⟨φ,b,c,_,hφ,hb,hc,hbound,hlim⟩ := P1S4Compact.sequence m hm r hr
  have hf : Limit m (r ∘ φ) b :=
    ⟨hr.comp hφ.tendsto_atTop,hb,fun x => hc.trans_le (hbound x).1,hlim⟩
  let u := fun j => ((p (σ (φ j))).y,(p (σ (φ j))).L)
  have hu (j) : u j ∈ closedBall (0:Plane) (R+D) ×ˢ Icc 0 R := by
    change (p (σ (φ j))).y ∈ closedBall (0:Plane) (R+D) ∧ (p (σ (φ j))).L ∈ Icc 0 R
    rw [mem_closedBall,dist_zero_right]
    exact ⟨(p _).input,(p _).positive.le,(p _).radius⟩
  obtain ⟨⟨y,L⟩,hK,ψ,hψ,ht⟩ :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).tendsto_subseq hu
  have hy : Tendsto (fun j => (p (σ (φ (ψ j)))).y) atTop (𝓝 y) :=
    (continuous_fst.tendsto (y,L)).comp ht
  have hL : Tendsto (fun j => (p (σ (φ (ψ j)))).L) atTop (𝓝 L) :=
    (continuous_snd.tendsto (y,L)).comp ht
  refine ⟨_,b,y,L,hf,hK.2.1,?_⟩
  funext x
  have h₁ := (limit_evaluation hl (tendsto_const_nhds (x:=x))).comp
    (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  have hg : Limit m ((r ∘ φ) ∘ ψ) b :=
    ⟨hf.1.comp hψ.tendsto_atTop,hb,hf.2.2.1,
      fun K hk ε he => hψ.tendsto_atTop.eventually (hlim K hk ε he)⟩
  have h₂ := limit_evaluation hg (hy.add (hL.smul (tendsto_const_nhds (x:=x))))
  exact tendsto_nhds_unique h₁ h₂

#print axioms limit_evaluation
#print axioms limit_zoom
end Helmholtz.P1S4Local
end
