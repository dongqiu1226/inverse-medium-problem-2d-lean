import NextB1Transit
import HourBCollar

/-! Identify the physical entrance coordinate and the terminal
arclength on one half-open lap. The discontinuity at the cut is
separate from grazing. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint)
open Helmholtz.Simple.Rigidity (circulation Traces momentum Away incidence time entryRate
  incidence_open arc_period arc_distinct Lens)
open scoped Topology Real ContDiff

set_option maxHeartbeats 2200000

variable {b s t u p : ℝ} {n : Medium} {U : Traces}

def lap (b : ℝ) := Ico (0:ℝ) (circulation b)
def others (b s : ℝ) := lap b \ {s}
def wrap (b t : ℝ) := if t < circulation b then t else t - circulation b
def ahead (b s t : ℝ) := if s < t then t-s else t+circulation b-s

theorem arc_point (b s : ℝ) : OpticalComparison.point b s = boundaryPoint b s := by
  ext i
  fin_cases i <;> simp [OpticalComparison.point,boundaryPoint] <;> ring

theorem wrap_mem (hs : s ∈ lap b) (hu : u ∈ Ioo (0:ℝ) (circulation b)) :
    wrap b (s+u) ∈ others b s := by
  have h₁ := hs.1
  have h₂ := hs.2
  have hu₁ := hu.1
  have hu₂ := hu.2
  unfold others lap wrap
  split_ifs with h
  · exact ⟨⟨by linarith,h⟩,show s+u ≠ s by linarith⟩
  exact ⟨⟨by linarith,by linarith⟩,show s+u-circulation b ≠ s by linarith⟩

theorem wrap_point (hb : 0 < b) (t : ℝ) :
    boundaryPoint b (wrap b t) = boundaryPoint b t := by
  unfold wrap
  split_ifs
  · rfl
  simpa using (arc_period hb (t-circulation b)).symm

theorem ahead_mem (hs : s ∈ lap b) (ht : t ∈ others b s) :
    ahead b s t ∈ Ioo (0:ℝ) (circulation b) := by
  have h₁ := hs.1
  have h₂ := hs.2
  have ht₁ := ht.1.1
  have ht₂ := ht.1.2
  have he : t ≠ s := ht.2
  unfold ahead
  split_ifs with h
  · exact ⟨by linarith,by linarith⟩
  have hh := (le_of_not_gt h).lt_of_ne he
  exact ⟨by linarith,by linarith⟩

theorem ahead_wrap (ht : t ∈ lap b) (s : ℝ) :
    wrap b (s + ahead b s t) = t := by
  have h₁ := ht.1
  have h₂ := ht.2
  unfold ahead wrap
  split_ifs <;> linarith

theorem ahead_point (hb : 0 < b) (s t : ℝ) :
    boundaryPoint b (s + ahead b s t) = boundaryPoint b t := by
  unfold ahead
  split_ifs
  · rw [show s+(t-s) = t by ring]
  rw [show s+(t+circulation b-s) = t+circulation b by ring]
  exact arc_period hb t

theorem separated (hb : 0 < b) (hs : s ∈ lap b) (ht : t ∈ others b s) :
    boundaryPoint b s ≠ boundaryPoint b t := by
  have he := arc_distinct hb (ahead_mem hs ht) s
  rw [ahead_point hb] at he
  exact he

def parameter (b : ℝ) (n : Medium) (s t : ℝ) := -entryRate (time b n.n) s t

theorem rate_point (n : Medium) (s : ℝ) {t t' : ℝ}
    (h : boundaryPoint b t = boundaryPoint b t') :
    parameter b n s t = parameter b n s t' := by
  unfold parameter entryRate time
  rw [h]

theorem ahead_parameter (hb : 0 < b) (hs : s ∈ lap b) (ht : t ∈ others b s) (n : Medium) :
    parameter b n s t = incidence b n.n s (ahead b s t) := by
  rw [incidence_open _ (ahead_mem hs ht)]
  exact rate_point n s (ahead_point hb s t).symm

structure LapChart (b : ℝ) (n : Medium) (U : Traces) : Prop where
  outer : 1 < b
  simple : SimpleDisc n b
  smooth : Away b n.n
  exit : ExitChart b n U

def endpoint (b : ℝ) (U : Traces) (q : ArcPair) : ArcPair :=
  (q.1,wrap b (q.1 + if q.2 ∈ momentum then U q.1 q.2 else 0))

theorem LapChart.lens (h : LapChart b n U) : Helmholtz.Simple.Rigidity.Lens b n.n U (normalized b n) :=
  normalized_lens h.outer h.simple h.exit

theorem LapChart.left (h : LapChart b n U) (hs : s ∈ lap b) (ht : t ∈ others b s) :
    parameter b n s t ∈ momentum ∧ endpoint b U (s,parameter b n s t) = (s,t) := by
  obtain ⟨hp,hu⟩ := h.lens.exit h.outer (collar _ _) h.smooth s (ahead_mem hs ht)
  rw [ahead_parameter (zero_lt_one.trans h.outer) hs ht]
  exact ⟨hp,by simp only [endpoint,if_pos hp,hu,ahead_wrap ht.1]⟩

theorem LapChart.right (h : LapChart b n U) (hs : s ∈ lap b) (hp : p ∈ momentum) :
    (endpoint b U (s,p)).2 ∈ others b s ∧
    parameter b n s (endpoint b U (s,p)).2 = p := by
  obtain ⟨hu,_,_⟩ := h.exit.exit s p hp
  simp only [endpoint,if_pos hp]
  refine ⟨wrap_mem hs hu,?_⟩
  rw [rate_point n s (wrap_point (zero_lt_one.trans h.outer) (s+U s p))]
  have he := h.lens.entry h.outer (collar _ _) h.smooth s hp
  rw [incidence_open _ hu] at he
  exact he

theorem LapChart.hits (h : LapChart b n U) {q : ArcPair} (hq : q ∈ incomingWindow b) :
    Hits b n q (endpoint b U q) := by
  have hp : q.2 ∈ momentum := hq.2
  obtain ⟨_,he,_⟩ := h.exit.exit q.1 q.2 hp
  simp only [Hits,endpoint,if_pos hp,arc_point,position_eq,wrap_point (zero_lt_one.trans h.outer)]
  exact ⟨trivial,he.symm⟩

theorem LapChart.bij (h : LapChart b n U) (hs : s ∈ lap b) :
    BijOn (parameter b n s) (others b s) momentum := by
  refine ⟨fun t ht => (h.left hs ht).1,?_,?_⟩
  · intro t ht r hr he
    have he' := congrArg (fun p => endpoint b U (s,p)) he
    rw [(h.left hs ht).2,(h.left hs hr).2] at he'
    exact congrArg Prod.snd he'
  intro p hp
  exact ⟨(endpoint b U (s,p)).2,h.right hs hp⟩

#print axioms LapChart.bij
#print axioms LapChart.hits
end Helmholtz.Simple.Upper.Incoming.Boundary
end
