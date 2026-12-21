import NextB3Separation

/-! Assemble the diagonal and off-diagonal arguments over the same
compact split family. The angle law, mixed derivatives and qualitative
description of the stationary set imply all constants in LocalCharts. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Adaptive
open Helmholtz.Data Helmholtz.Paper.Stationary
open Helmholtz.Simple.FiniteMorse Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1600000

variable {A : Type} [TopologicalSpace A] [CompactSpace A]
  {F : A → Optics} {L D R H m W : ℝ} {q : PairX}

theorem extend_pair (hR : D < R) (hq : Distinct D q) : Distinct R q :=
  ⟨ball_subset_ball hR.le hq.1,ball_subset_ball hR.le hq.2.1,hq.2.2⟩

structure Rays (F : A → Optics) (E : Set A) (R D L H m W : ℝ) : Prop extends LapData F R D L where
  jets : ∀ a ∈ E, Mixed (F a) R H
  pos : 0 < H
  slow : 0 < m
  straight : m ≤ 1
  fast : 1 ≤ W
  angles : ∀ a ∈ E, ∀ q, Distinct D q → AngleLaw (F a) q m W H
  only : ∀ a q, Distinct D q → OnlyEnds (F a) q L
  critical : ∀ a q, Distinct D q → ∀ e, deriv (reducedPhase (F a) q) ((F a).endpoint q e) = 0
  distinct : ∀ a q, Distinct D q → ∀ e, chord L ((F a).endpoint q e) ((F a).endpoint q (!e)) ≠ 0

namespace Rays
variable {E : Set A} (h : Rays F E R D L H m W)
include h

theorem nonflat :
    ∃ c, 0 < c ∧ ∀ a ∈ E, ∀ q, Distinct D q → ∀ t, c ≤ pairSize (reducedPhase (F a) q) t := by
  let B := m/(2*W+W^2)
  have hW := zero_lt_one.trans_le h.fast
  have hm := h.slow
  have hH := h.pos
  have hB : 0 < B := by unfold B; positivity
  let ε := B/(4*H)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨d,hd,hfar⟩ := h.toLapData.far hε
  refine ⟨min d (B/2),lt_min hd (half_pos hB),?_⟩
  intro a ha q hq t
  rcases le_total ε (gapRadius q) with hρ|hρ
  · exact (min_le_left _ _).trans (hfar a q hq hρ t)
  refine (min_le_right _ _).trans ?_
  have hh : B ≤ pairSize (reducedPhase (F a) q) t + 2*H*gapRadius q :=
    near_nonflat (h.angles a ha q hq) (h.jets a ha) (extend_pair h.radius hq) h.fast t
  have hs := (le_div_iff₀ (show 0 < 4*H by positivity)).mp hρ
  linarith

theorem periodic (a : A) {q : PairX} (hq : Distinct D q) :
    Function.Periodic (reducedPhase (F a) q) L := by
  have hq' := extend_pair h.radius hq
  intro t
  simp only [reducedPhase,Optics.phase,h.lap a _ hq'.1 t,h.lap a _ hq'.2.1 t]

theorem uniform {ι : Type} {S : Set ι} {P : ι → Optics}
    (surj : ∀ n ∈ S, ∃ a ∈ E, F a = P n) : Nonempty (UniformPhase S P D L) := by
  obtain ⟨c,hc,hp⟩ := h.nonflat
  obtain ⟨sep,hs,he⟩ := circular_gap h.length h.pos hc
  let J := max H (max (H+H) (composeCost H W 3))
  have hJ : H ≤ J := le_max_left _ _
  have hK : H+H ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  have hL : composeCost H W 3 ≤ J := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨⟨m,W,J,c,sep,1,h.length,h.slow,h.straight,h.fast,hc,hs,zero_lt_one,?_,?_⟩⟩
  · intro n hn q hq
    obtain ⟨a,ha,heq⟩ := surj n hn
    rw [← heq]
    have hq' := extend_pair h.radius hq
    have hu := (h.jets a ha).fourth hq'
    have hv := reduced_high hq.gap ((h.jets a ha).travel _ hq'.1) ((h.jets a ha).travel _ hq'.2.1)
    refine ⟨hu.mono hJ,hv.mono (div_le_div_of_nonneg_right hK hq.gap.le),?_,
      h.critical a q hq,?_,fun _ e => angle_jet (h.angles a ha q hq) (h.jets a ha) hq' hJ hL e⟩
    · exact fun e => he _ hu.down (h.periodic a hq) (hp a ha q hq) _ _
        (h.critical a q hq e) (h.critical a q hq (!e)) (h.distinct a q hq e)
    intro e
    have hh := hp a ha q hq ((F a).endpoint q e)
    rwa [pairSize,h.critical a q hq e,abs_zero,zero_add,reduced_hess] at hh
  intro η hη
  obtain ⟨d,hd,hu⟩ := exclude_constant h.length hη hc h.pos
  refine ⟨d,hd,?_⟩
  intro n hn q hq
  obtain ⟨a,ha,heq⟩ := surj n hn
  rw [← heq]
  exact hu _ _ ((h.jets a ha).fourth (extend_pair h.radius hq)).down (hp a ha q hq) (h.only a q hq)

theorem charts {ι : Type} {S : Set ι} {P : ι → Optics}
    (surj : ∀ n ∈ S, ∃ a ∈ E, F a = P n) :
    ∃ δ, 0 < δ ∧ HasCharts S P D L δ := by
  obtain ⟨p⟩ := h.uniform surj
  exact p.charts
end Rays

#print axioms Rays.nonflat
#print axioms Rays.charts
end Helmholtz.Simple.Upper.Adaptive
end
