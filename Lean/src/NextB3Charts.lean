import NextB3Center
import HourBFinite

/-! main.tex 1749–1846. Selection of a single arc family before any
frequency or amplitude is fixed. All constants are common to the family.
In particular the angular comparison is used only below the small
threshold, and the fifth arclength derivative is never used there. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Adaptive
open Helmholtz.Data Helmholtz.Paper.Stationary
open Helmholtz.Simple.FiniteMorse Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1600000

variable {L D m W H c sep r₀ : ℝ} {F : Optics} {q : PairX} {e : Bool}

def Angular (F : Optics) (q : PairX) (e : Bool) (m W H : ℝ) :=
  ∃ (U : ArcParam) (g : ℝ → ℝ), Controlled 3 W U.w ∧ (∀ x, m ≤ U.w x) ∧
    Controlled 5 H g ∧
    Controlled 3 (H*gapRadius q)
      (fun x => pullback U (reducedPhase F q) (F.endpoint q e) x - g x)

def Excludes (F : Optics) (q : PairX) (L η d : ℝ) :=
  ∀ t, (∀ e, η ≤ chord L (F.endpoint q e) t) →
    d ≤ |deriv (reducedPhase F q) t|

structure PhaseInput (F : Optics) (q : PairX) (L m W H c sep r₀ : ℝ) : Prop where
  arc : Controlled 4 H (reducedPhase F q)
  fifth : Controlled 5 (H/gapRadius q) (reducedPhase F q)
  apart : ∀ e, sep ≤ chord L (F.endpoint q e) (F.endpoint q (!e))
  critical : ∀ e, deriv (reducedPhase F q) (F.endpoint q e) = 0
  lower : ∀ e, c ≤ F.hess q e
  angular : gapRadius q < r₀ → ∀ e, Angular F q e m W H

structure UniformPhase {ι : Type} (S : Set ι) (P : ι → Optics) (D L : ℝ) where
  m : ℝ
  W : ℝ
  H : ℝ
  c : ℝ
  sep : ℝ
  r₀ : ℝ
  period : 0 < L
  speed : 0 < m
  low : m ≤ 1
  high : 1 ≤ W
  pin : 0 < c
  separate : 0 < sep
  threshold : 0 < r₀
  data : ∀ n ∈ S, ∀ q, Distinct D q → PhaseInput (P n) q L m W H c sep r₀
  exclude : ∀ η : ℝ, 0 < η → ∃ d, 0 < d ∧
    ∀ n ∈ S, ∀ q, Distinct D q → Excludes (P n) q L η d

theorem orient_compare {B : ℝ} (h : Angular F q e m W H) (hB : H ≤ B)
    (hq : 0 < gapRadius q) :
    ∃ (U : ArcParam) (g : ℝ → ℝ), Controlled 3 W U.w ∧ (∀ x, m ≤ U.w x) ∧
      Controlled 5 B g ∧ Controlled 3 (B*gapRadius q) (fun x => atPoint F q e U x-g x) := by
  obtain ⟨U,g,hw,hl,hg,hh⟩ := h
  let σ := signAt (reducedPhase F q) (F.endpoint q e)
  have hσ : |σ| = 1 := sign_norm _ _
  refine ⟨U,scaleBy σ g,hw,hl,(ctrl_sign hσ hg).mono hB,?_⟩
  have h' := ctrl_sign hσ (hh.mono (mul_le_mul_of_nonneg_right hB hq.le))
  unfold scaleBy at h'
  simpa only [atPoint,orient,scaleBy,mul_sub,σ] using! h'

variable {ι : Type} {S : Set ι} {P : ι → Optics}

def HasCharts (S : Set ι) (P : ι → Optics) (D L δ : ℝ) :=
  ∀ T : ℝ, 0 < T → ∃ h : ChartSizes, ∀ n ∈ S,
    LocalCharts h (P n) (patch L δ) D L T

theorem UniformPhase.charts (h : UniformPhase S P D L) :
    ∃ δ, 0 < δ ∧ HasCharts S P D L δ := by
  obtain ⟨s,hm,hw,hβ,hc⟩ := stage_exists h.period h.pin h.speed h.low h.high
    (max h.H (composeCost h.H h.W 4))
  have hH := (le_max_left _ _).trans hβ
  have hC : composeCost h.H s.W 4 ≤ s.β := by rw [hw]; exact (le_max_right _ _).trans hβ
  have hα : 3*s.α ≤ h.c*s.m^2 := by rw [hm]; exact hc
  obtain ⟨w,wsmall⟩ := windows_exist s.toScale.positive s.toScale.short h.separate
    (lt_min h.threshold (div_pos s.lower s.toScale.beta))
  obtain ⟨d,hd,hoff⟩ := h.exclude _ w.gap
  refine ⟨w.δ,w.width,?_⟩
  intro T hT
  obtain ⟨M,hM⟩ := caps_exist s D T
  let sizes : ChartSizes := ⟨s.R,s.α,s.β,s.u,M,w.r,d,s.pos,s.lower,s.sub,s.win,
    hT.le.trans hM.bare,w.radius,hd⟩
  refine ⟨sizes,?_⟩
  intro n hn q hq z a b ha hb _ _ hsa hsb
  have hp := h.data n hn q hq
  by_cases ht : ∀ e, 2*w.η ≤ chord L z ((P n).endpoint q e)
  · exact Or.inl (away w ha hb hsa hsb hp.arc.down ht (hoff n hn q hq) hM.bare
      (hH.trans hM.phase))
  push_neg at ht
  obtain ⟨e,he⟩ := ht
  have hA : Localized (s:=s) w z T a b := ⟨ha,hb,hsa,hsb⟩
  have hf : Focus s w (P n) q e z D h.H h.c :=
    ⟨he,hp.apart e,hq,hp.critical e,hp.lower e,h.pin,hα,hp.arc,hC⟩
  refine Or.inr (Or.inr ⟨hf.arc hM hA (hp.fifth.mono (div_le_div_of_nonneg_right
    hH hq.gap.le)),?_⟩)
  intro hρ
  have hρ' := hρ.trans_le wsmall
  have hsmall := hp.angular (hρ'.trans_le (min_le_left _ _)) e
  obtain ⟨U,g,hu,hv,hg,hh⟩ := orient_compare hsmall hH hq.gap
  have hs : s.toScale.Speed U := by
    change Controlled 3 s.W U.w ∧ ∀ x ∈ zone s.R, s.m ≤ U.w x
    rw [hm,hw]
    exact ⟨hu,fun x _ => hv x⟩
  apply hf.angle hM hA hs hg hh
  rw [mul_comm]
  exact (le_div_iff₀ s.toScale.beta).mp (hρ'.le.trans (min_le_right _ _))

#print axioms orient_compare
#print axioms UniformPhase.charts
end Helmholtz.Simple.Upper.Adaptive
end
