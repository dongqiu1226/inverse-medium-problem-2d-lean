import NextB3Exclude

/-! Compactness off a fixed diagonal tube. Work with the compact
parameter space of the enlarged family. The test for nondegeneracy
is independent of any arclength choice for critical points. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Adaptive
open Helmholtz.Data Helmholtz.Paper.Stationary
open Helmholtz.Simple.FiniteMorse Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1400000

variable {A : Type} [TopologicalSpace A] [CompactSpace A]
  {F : A → Optics} {L D R H m W : ℝ}

abbrev Spot (A : Type) := A × PairX × ℝ
def scan (A : Type) (D L : ℝ) : Set (Spot A) :=
  univ ×ˢ (closedBall (0:Plane) D ×ˢ closedBall (0:Plane) D) ×ˢ Icc 0 L

def avoid (A : Type) (D L ε : ℝ) := scan A D L ∩ {p | ε ≤ gapRadius p.2.1}

theorem compact_avoid (A : Type) [TopologicalSpace A] [CompactSpace A] (D L ε : ℝ) :
    IsCompact (avoid A D L ε) := by
  have hg : Continuous (fun p : Spot A => gapRadius p.2.1) := by
    unfold gapRadius; fun_prop
  exact (isCompact_univ.prod (((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _)).prod isCompact_Icc)).inter_right
    (isClosed_le continuous_const hg)

theorem scan_pair {ε : ℝ} (hε : 0 < ε) (hR : D < R) {p : Spot A}
    (hp : p ∈ avoid A D L ε) : Distinct R p.2.1 := by
  refine ⟨closedBall_subset_ball hR hp.1.2.1.1,closedBall_subset_ball hR hp.1.2.1.2,?_⟩
  have hh := hε.trans_le hp.2
  exact sub_ne_zero.mp (norm_pos_iff.mp hh)

def JointSlab (F : A → Optics) (D L : ℝ) : Prop :=
  ∀ j ∈ Icc (1:ℕ) 2, ∀ i : Bool,
    ContinuousOn (fun p : Spot A => slab (F p.1) j p.2.2
      (if i then p.2.1.1 else p.2.1.2)) (scan A D L)

def BasicArcs (G : Optics) (R : ℝ) :=
  ∀ x ∈ InDisk R, Differentiable ℝ (G.travel x) ∧ Differentiable ℝ (deriv (G.travel x))

theorem diff_ratio {f g : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (d : ℝ) :
    deriv (fun t => (f t-g t)/d) = fun t => (deriv f t-deriv g t)/d :=
  funext fun t => (((hf t).hasDerivAt.sub (hg t).hasDerivAt).div_const _).deriv

theorem BasicArcs.reduced_iter {G : Optics} (h : BasicArcs G R)
    {q : PairX} (hq : Distinct R q) {j : ℕ} (hj : j ∈ Icc (1:ℕ) 2) (t : ℝ) :
    iteratedDeriv j (reducedPhase G q) t =
      (slab G j t q.1-slab G j t q.2)/gapRadius q := by
  obtain ⟨hx,hy⟩ := h _ hq.1
  obtain ⟨hz,hw⟩ := h _ hq.2.1
  have he : j = 1 ∨ j = 2 := by rcases hj with ⟨hl,hu⟩; omega
  rw [show reducedPhase G q = fun t => (G.travel q.1 t - G.travel q.2 t) / gapRadius q from rfl]
  rcases he with rfl|rfl
  · simp only [iteratedDeriv_one,slab,reducedPhase,Optics.phase,diff_ratio hx hz]
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,slab,reducedPhase,Optics.phase,
    diff_ratio hx hz,diff_ratio hy hw]

theorem phase_cont {ε : ℝ} (hε : 0 < ε) (hR : D < R)
    (hf : ∀ a, BasicArcs (F a) R) (hc : JointSlab F D L)
    {j : ℕ} (hj : j ∈ Icc (1:ℕ) 2) :
    ContinuousOn (fun p : Spot A => iteratedDeriv j
      (reducedPhase (F p.1) p.2.1) p.2.2) (avoid A D L ε) := by
  have hg : Continuous (fun p : Spot A => gapRadius p.2.1) := by
    unfold gapRadius; fun_prop
  have hx := (hc j hj true).mono (show avoid A D L ε ⊆ scan A D L from inter_subset_left)
  have hy := (hc j hj false).mono (show avoid A D L ε ⊆ scan A D L from inter_subset_left)
  refine (ContinuousOn.div (hx.sub hy) hg.continuousOn
    (fun p hp => (hε.trans_le hp.2).ne')).congr ?_
  intro p hp
  exact (hf p.1).reduced_iter (scan_pair hε hR hp) hj _

theorem positive_min {X : Type} [TopologicalSpace X] {s : Set X} {g : X → ℝ}
    (hs : IsCompact s) (hc : ContinuousOn g s) (hp : ∀ x ∈ s, 0 < g x) :
    ∃ d, 0 < d ∧ ∀ x ∈ s, d ≤ g x := by
  by_cases h : s.Nonempty
  · obtain ⟨x,hx,hm⟩ := hs.exists_isMinOn h hc
    exact ⟨g x,hp x hx,fun _ hy => hm hy⟩
  exact ⟨1,zero_lt_one,fun y hy => (h ⟨y,hy⟩).elim⟩

structure LapData (F : A → Optics) (R D L : ℝ) : Prop where
  radius : D < R
  length : 0 < L
  basic : ∀ a, BasicArcs (F a) R
  joint : JointSlab F D L
  lap : ∀ a, ∀ x ∈ InDisk R, Function.Periodic ((F a).travel x) L
  simple : ∀ a q, Distinct R q → ∀ t, deriv (reducedPhase (F a) q) t = 0 →
    d2 (reducedPhase (F a) q) t ≠ 0

namespace LapData
variable (h : LapData F R D L)
include h

theorem periodic (a : A) {q : PairX} (hq : Distinct R q) :
    Function.Periodic (pairSize (reducedPhase (F a) q)) L := by
  have hp : Function.Periodic (reducedPhase (F a) q) L := by
    intro t
    simp only [reducedPhase,Optics.phase,h.lap a _ hq.1 t,h.lap a _ hq.2.1 t]
  obtain ⟨hx,hy⟩ := h.basic a _ hq.1
  obtain ⟨hz,hw⟩ := h.basic a _ hq.2.1
  have hd : Differentiable ℝ (reducedPhase (F a) q) := (hx.sub hz).div_const _
  have hd' : Differentiable ℝ (deriv (reducedPhase (F a) q)) := by
    unfold reducedPhase Optics.phase
    rw [diff_ratio hx hz]
    exact (hy.sub hw).div_const _
  have hv := periodic_derivative hd hp
  have hu := periodic_derivative hd' hv
  intro t
  simp only [pairSize,d2,hv t,hu t]

theorem far {ε : ℝ} (hε : 0 < ε) :
    ∃ d, 0 < d ∧ ∀ a q, Distinct D q → ε ≤ gapRadius q →
      ∀ t, d ≤ pairSize (reducedPhase (F a) q) t := by
  let g := fun p : Spot A => pairSize (reducedPhase (F p.1) p.2.1) p.2.2
  have hc : ContinuousOn g (avoid A D L ε) := by
    have hv := phase_cont hε h.radius h.basic h.joint (show 1 ∈ Icc (1:ℕ) 2 by decide)
    have hu := phase_cont hε h.radius h.basic h.joint (show 2 ∈ Icc (1:ℕ) 2 by decide)
    simpa only [g,pairSize,d2_iter,iteratedDeriv_one] using! hv.abs.add hu.abs
  have hp (p : Spot A) (v : p ∈ avoid A D L ε) : 0 < g p := by
    have hq := scan_pair hε h.radius v
    unfold g pairSize
    by_cases he : deriv (reducedPhase (F p.1) p.2.1) p.2.2 = 0
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _)
        (abs_pos.mpr (h.simple p.1 _ hq _ he))
    exact add_pos_of_pos_of_nonneg (abs_pos.mpr he) (abs_nonneg _)
  obtain ⟨d,hd,hh⟩ := positive_min (compact_avoid A D L ε) hc hp
  refine ⟨d,hd,?_⟩
  intro a q hq he t
  have hu : Distinct R q :=
    ⟨ball_subset_ball h.radius.le hq.1,ball_subset_ball h.radius.le hq.2.1,hq.2.2⟩
  obtain ⟨u,hu',hv⟩ := reduce_period h.length t
  rw [← hv _ (h.periodic a hu)]
  exact hh (a,q,u) ⟨⟨mem_univ _,⟨ball_subset_closedBall hq.1,
    ball_subset_closedBall hq.2.1⟩,hu'⟩,he⟩

end LapData
#print axioms LapData.far
end Helmholtz.Simple.Upper.Adaptive
end
