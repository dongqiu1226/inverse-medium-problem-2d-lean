import P1S5ActualCharts
import P1S5Passage
import P1S5Close

/-!
Class C. Lemma 5.9, source/main.tex 3221–3231.
The observation angles lie in one period. Outside the chosen
period the auxiliary distance is zero, so a constant arc suffices.
-/
noncomputable section
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation Set Metric Filter MeasureTheory
open Helmholtz.P1S5Flow
open scoped Topology NNReal ENNReal ContDiff
set_option maxHeartbeats 1400000


open Helmholtz.Concentration.Lines.Endpoint (circlePoint_norm)
open Helmholtz.P1ChordArea (Pair valid start finish innerAt Charts
  Decomposition charts_of_relation direction_norm)
variable {B e : ℝ} {u v : Helmholtz.Data.Medium} {L : ℝ≥0}
    {J : ℕ} {μ ν : MetricJet} {n : Medium}

def OuterRays (B : ℝ) (n : Medium) :=
  ∀ x ∈ canonicalSet, ∃ g : Minimizer n B,
    g.x 0 = outerPoint B x.1 ∧ g.x 1 = outerPoint B x.2

theorem outer_rays (hM : WholePlaneMinima) (hn : closeTwo n e)
    (hf : flatHalf n) (hb : 1 ≤ B) (he : e ≤ admissibleSize B) : OuterRays B n := by
  have hb' : 0 < B := by linarith
  intro x _
  exact minimizing_ray hM hn (admissibleSize_le hb he).1 hf
    (circlePoint_norm hb' (B*x.1)) (circlePoint_norm hb' (B*x.2))

def observed (B : ℝ) (u : Helmholtz.Data.Medium) (x : Pair) :=
  distance B (outerPoint B x.1) (outerPoint B x.2) u.n

open Classical in
def limited (B : ℝ) (u : Helmholtz.Data.Medium) (x : Pair) :=
  if x ∈ canonicalSet then observed B u x else 0

theorem zero_arc (hb : 1 ≤ B) :
    ∃ a : OuterArc (8*B), ∀ u, a.cost u = 0 := by
  refine ⟨⟨fun _ => direction 0,contDiff_const,?_,?_⟩,?_⟩
  · intro t _
    rw [direction_norm]
    norm_num
  · simp
    linarith
  intro u
  simp [Helmholtz.P1ChordArea.Arc.cost,Helmholtz.Simple.OpticalComparison.length]

theorem decomposition (hu : innerAgreement J μ u) (hv : innerAgreement J ν v)
    (hn : closeTwo u.n e) (hf : flatHalf u.n)
    (hb : 1 ≤ B) (he : e ≤ admissibleSize B)
    (hl : LipschitzOnWith L (fun z => (start z,finish z)) valid)
    (hr : OuterRays B u.n) :
    ∃ A : Charts (Fintype.card Sheet) ⟨chartRate B L,chart_nonneg hb L⟩,
      Decomposition A v u (limited B v) (limited B u) (innerAt J ν) (innerAt J μ) (8*B) := by
  obtain ⟨A,hA⟩ := charts_of_relation (L:=⟨chartRate B L,chart_nonneg hb L⟩)
    (rayRelation B u.n) (ray_lipschitz hn hf hb he hl)
  refine ⟨A,?_⟩
  intro x
  by_cases hx : x ∈ canonicalSet
  · obtain ⟨g,hg₀,hg₁⟩ := hr x hx
    simp only [limited,if_pos hx,observed,←hg₀,←hg₁]
    have he' := (admissibleSize_le hb he).1
    by_cases ho : ∀ t ∈ seg, 1/6 ≤ ‖g.x t‖
    · exact Or.inl (outside_inequalities (u:=u) g hn he' hf ho v)
    push Not at ho
    obtain ⟨c,hc,hc'⟩ := ho
    obtain ⟨p⟩ := make_passage g hb hc hc'
    obtain ⟨z,hz,hs,ht⟩ := passage_chord g hn hb he p
    obtain ⟨i,hi⟩ := has_sheet hx
    obtain ⟨j,hj,hj'⟩ := hA i z x ⟨hi,hz,g,p,hg₀,hg₁,hs,ht⟩
    right
    refine ⟨j,z,hj,hj',?_⟩
    rw [inner_chord hu hz hs ht,inner_chord hv hz hs ht]
    exact split_inequalities (u:=u) g p hn he' hf hb v
  obtain ⟨a,ha⟩ := zero_arc hb
  exact Or.inl ⟨a,by simp [limited,hx,ha],by simp [limited,hx,ha]⟩

#print axioms outer_rays
#print axioms zero_arc
#print axioms decomposition
end Helmholtz.Concentration.P1S5Geometry
end
