import P1S5Replacement

/-!
Class C. Lemma 5.9, source/main.tex 3226–3231.
Split a minimizing geodesic into three pieces and compare with one
interior replacement. The equality for the reference distance follows
from the two opposite inequalities.
-/
noncomputable section
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation Set Metric Filter MeasureTheory
open Helmholtz.P1S5Flow
open scoped Topology NNReal ENNReal ContDiff
set_option maxHeartbeats 1400000

variable {B e : ℝ} {u v : Helmholtz.Data.Medium}

theorem split_inequalities (g : Minimizer u.n B) (p : Passage g.toRay)
    (hn : closeTwo u.n e) (he : e ≤ 1/2) (hf : flatHalf u.n)
    (hb : 1 ≤ B) (v : Helmholtz.Data.Medium) :
    ∃ a b : OuterArc (8*B),
      distance B (g.x 0) (g.x 1) u.n =
        a.cost u + distance (1/3) (g.x p.s) (g.x p.t) u.n + b.cost u ∧
      distance B (g.x 0) (g.x 1) v.n ≤
        a.cost v + distance (1/3) (g.x p.s) (g.x p.t) v.n + b.cost v := by
  have hs : ‖g.x p.s‖ ≤ B := by rw [p.first]; linarith
  have ht : ‖g.x p.t‖ ≤ B := by rw [p.last]; linarith
  have hst := p.enter.trans p.exit
  obtain ⟨a,ha,h₁⟩ := ray_piece (u:=u) g hn he hf le_rfl p.left (hst.le.trans p.right)
    g.first.le hs (fun t h => (by norm_num : (1:ℝ)/6 ≤ 1/3).trans (p.before t h))
  obtain ⟨b,hb',h₂⟩ := ray_piece (u:=u) g hn he hf (p.left.trans hst.le) p.right le_rfl
    ht g.last.le (fun t h => (by norm_num : (1:ℝ)/6 ≤ 1/3).trans (p.after t h))
  have hg : Admissible (1/3) (g.x p.s) (g.x p.t) p.middle.x := by
    have h := p.middle.disk_path hn he hf p.middle_first.le p.middle_last.le
    simpa only [Passage.middle,Ray.reparam_first,Ray.reparam_last] using h
  refine ⟨a,b,?_,?_⟩
  · refine le_antisymm ?_ ?_
    · rw [arc_cost,arc_cost]
      exact distance_insert hb ha hb' hg u
    have h₃ := (competitor hg u.n).trans_eq p.middle.optical_length
    have ht' : p.middle.len = (p.t-p.s)*g.len := by
      simp only [Passage.middle,Ray.reparam,abs_of_pos p.gap]
    rw [ht'] at h₃
    rw [g.realizes,h₁,h₂]
    linarith only [h₃]
  rw [arc_cost,arc_cost]
  exact distance_insert hb ha hb' hg v

theorem outside_inequalities (g : Minimizer u.n B)
    (hn : closeTwo u.n e) (he : e ≤ 1/2) (hf : flatHalf u.n)
    (ho : ∀ t ∈ seg, 1/6 ≤ ‖g.x t‖) (v : Helmholtz.Data.Medium) :
    ∃ a : OuterArc (8*B), distance B (g.x 0) (g.x 1) u.n = a.cost u ∧
      distance B (g.x 0) (g.x 1) v.n ≤ a.cost v := by
  obtain ⟨a,ha,he'⟩ := ray_piece (u:=u) g hn he hf le_rfl zero_le_one le_rfl
    g.first.le g.last.le ho
  refine ⟨a,by rw [g.realizes,he',sub_zero,one_mul],?_⟩
  rw [arc_cost]
  exact competitor ha v.n

#print axioms split_inequalities
#print axioms outside_inequalities
end Helmholtz.Concentration.P1S5Geometry
end
