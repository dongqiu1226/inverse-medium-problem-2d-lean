import CompleteCenter

/-!
Appendix A. Define the negative arrival time from nested domains by
a largest time of membership. This file proves coverage, uniqueness
and continuity at the final point. It uses no differentiability of an
inverse at the final point and no global choice of an angular coordinate.
-/
noncomputable section
open Set Filter
open scoped Topology
open Helmholtz.Concentration
namespace Helmholtz.Concentration.Shortening.Rounding

abbrev Domains := ℝ → Set Plane

/-- Geometric data still required of a shrinking family. The two
time hypotheses are closedness of membership and persistence of
interior membership. No level function is part of the data. -/
structure Nested (D : Domains) (p : Plane) (E : ℝ) : Prop where
  lifetime : 0 < E
  point : D E = {p}
  inclusion : ∀ t ∈ Icc 0 E, ∀ s ∈ Icc 0 E, t < s → D s ⊆ interior (D t)
  closedTime : ∀ x, IsClosed {t ∈ Icc 0 E | x ∈ D t}
  openTime : ∀ x, ∀ t ∈ Ico 0 E, x ∈ interior (D t) →
    ∀ᶠ s in 𝓝 t, s ∈ Icc 0 E → x ∈ D s

def times (D : Domains) (E : ℝ) (x : Plane) := {t ∈ Icc 0 E | x ∈ D t}
def last (D : Domains) (E : ℝ) (x : Plane) := sSup (times D E x)
def arrival (D : Domains) (E : ℝ) (x : Plane) := -last D E x

variable {D : Domains} {p x : Plane} {E : ℝ}

theorem Nested.maximum (h : Nested D p E) (hx : x ∈ D 0) :
    IsGreatest (times D E x) (last D E x) := by
  have hs : IsCompact (times D E x) :=
    isCompact_Icc.of_isClosed_subset (h.closedTime x) (fun _ hy => hy.1)
  have hn : (times D E x).Nonempty := ⟨0,⟨le_rfl,h.lifetime.le⟩,hx⟩
  obtain ⟨s,hs,hmax⟩ := hs.exists_isMaxOn hn continuousOn_id
  have hg : IsGreatest (times D E x) s := ⟨hs,fun _ hy => hmax hy⟩
  rw [last,hg.csSup_eq]
  exact hg

theorem Nested.initial (h : Nested D p E) {t : ℝ} (ht : t ∈ Icc 0 E)
    (hx : x ∈ D t) : x ∈ D 0 := by
  rcases ht.1.eq_or_lt with he | he
  · rwa [he]
  · exact interior_subset (h.inclusion 0 ⟨le_rfl,h.lifetime.le⟩ t ht he hx)

theorem Nested.center (h : Nested D p E) : arrival D E p = -E := by
  have hp : p ∈ D E := by simp [h.point]
  have ht : E ∈ Icc (0:ℝ) E := ⟨h.lifetime.le,le_rfl⟩
  have hi := h.maximum (h.initial ht hp)
  exact congrArg Neg.neg (le_antisymm hi.1.1.2 (hi.2 ⟨ht,hp⟩))

theorem Nested.persists (h : Nested D p E) {t : ℝ} (ht : t ∈ Ico 0 E)
    (hx : x ∈ interior (D t)) : ∃ s ∈ times D E x, t < s := by
  obtain ⟨a,ha,hb⟩ := Metric.mem_nhds_iff.mp (h.openTime x t ht hx)
  let b := min (a/2) ((E-t)/2)
  have hp : 0 < b := lt_min (by positivity) (by linarith [ht.2])
  have ht' : t+b ∈ Icc 0 E := by
    refine ⟨ht.1.trans (le_add_of_nonneg_right hp.le),?_⟩
    unfold b
    linarith [min_le_right (a/2) ((E-t)/2),ht.2]
  have he : t+b ∈ Metric.ball t a := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hp]
    unfold b
    linarith [min_le_left (a/2) ((E-t)/2)]
  exact ⟨t+b,⟨ht',hb he ht'⟩,lt_add_of_pos_right _ hp⟩

theorem Nested.boundary (h : Nested D p E) (hx : x ∈ interior (D 0)) (hn : x ≠ p) :
    last D E x ∈ Ioo 0 E ∧ x ∈ D (last D E x) \ interior (D (last D E x)) := by
  have hg := h.maximum (interior_subset hx)
  obtain ⟨s,hs,hp⟩ := h.persists ⟨le_rfl,h.lifetime⟩ hx
  have h₀ := hp.trans_le (hg.2 hs)
  have h₁ : last D E x < E := by
    refine hg.1.1.2.lt_of_ne ?_
    intro he
    have hm := hg.1.2
    rw [he,h.point] at hm
    exact hn hm
  refine ⟨⟨h₀,h₁⟩,hg.1.2,?_⟩
  intro hi
  obtain ⟨u,hu,hq⟩ := h.persists ⟨h₀.le,h₁⟩ hi
  exact (not_lt.mpr (hg.2 hu)) hq

/-- Every parametrized boundary point, in any angular chart, has
the same arrival time. Strict nesting rules out later occurrences. -/
theorem Nested.arrival_eq (h : Nested D p E) {t : ℝ} (ht : t ∈ Icc 0 E)
    (hx : x ∈ D t \ interior (D t)) : arrival D E x = -t := by
  have hg := h.maximum (h.initial ht hx.1)
  have he : last D E x = t := by
    refine le_antisymm (le_of_not_gt ?_) (hg.2 ⟨ht,hx.1⟩)
    intro h'
    exact hx.2 (h.inclusion t ht _ hg.1.1 h' hg.1.2)
  rw [arrival,he]

theorem Nested.distinct (h : Nested D p E) {s t : ℝ} (hs : s ∈ Icc 0 E)
    (ht : t ∈ Icc 0 E) (hx : x ∈ D s \ interior (D s))
    (hy : x ∈ D t \ interior (D t)) : s = t := by
  linarith [h.arrival_eq hs hx,h.arrival_eq ht hy]

theorem Nested.final_continuity (h : Nested D p E) :
    ContinuousAt (arrival D E) p := by
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let t := E - min (E/2) (ε/2)
  have h₀ : 0 < t := by unfold t; linarith [h.lifetime,min_le_left (E/2) (ε/2)]
  have h₁ : t < E := sub_lt_self _ (lt_min (by linarith [h.lifetime]) (by positivity))
  have ht : t ∈ Icc 0 E := ⟨h₀.le,h₁.le⟩
  have hp : p ∈ interior (D t) :=
    h.inclusion t ht E ⟨h.lifetime.le,le_rfl⟩ h₁ (by simp [h.point])
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  refine ⟨r,hr,?_⟩
  intro x hx
  have hx' : x ∈ D t := hb (Metric.mem_ball.mpr hx)
  have hg := h.maximum (h.initial ht hx')
  have hm : t ≤ last D E x := hg.2 ⟨ht,hx'⟩
  rw [h.center,arrival,Real.dist_eq,abs_lt]
  have hl : E - ε/2 ≤ t := by unfold t; linarith [min_le_right (E/2) (ε/2)]
  constructor <;> linarith [hg.1.1.2]

#print axioms Nested.maximum
#print axioms Nested.initial
#print axioms Nested.center
#print axioms Nested.persists
#print axioms Nested.boundary
#print axioms Nested.arrival_eq
#print axioms Nested.distinct
#print axioms Nested.final_continuity

end Helmholtz.Concentration.Shortening.Rounding
end
