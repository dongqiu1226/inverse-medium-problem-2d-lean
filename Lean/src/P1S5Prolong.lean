import P1S5OuterRay

/-!
Class C. Lemma 5.9, source/main.tex 3221–3226.
Extend a finite geodesic by its two tangent lines. At both endpoints
the second derivative vanishes, since the medium is flat there.
-/
noncomputable section
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation Set Metric Filter MeasureTheory

open scoped Topology NNReal ENNReal ContDiff
set_option maxHeartbeats 1400000


variable {n : Medium} {B e t : ℝ}

structure SegmentRay (n : Medium) (B : ℝ) where
  x : Arc
  v : Arc
  a : Arc
  len : ℝ
  hx : ∀ t ∈ seg, HasDerivAt x (v t) t
  hv : ∀ t ∈ seg, HasDerivAt v (a t) t
  law : ∀ t ∈ seg, opticalLaw n (x t) (v t) (a t)
  speed : ∀ t ∈ seg, Real.sqrt (n (x t)) * ‖v t‖ = len
  first : ‖x 0‖ = B
  last : ‖x 1‖ = B

def prolong (f v : Arc) (t : ℝ) :=
  if t < 0 then f 0 + t • v 0 else if 1 < t then f 1 + (t-1) • v 1 else f t

def hold (v : Arc) (t : ℝ) :=
  if t < 0 then v 0 else if 1 < t then v 1 else v t

theorem prolong_inside (f v : Arc) (ht : t ∈ seg) : prolong f v t = f t := by
  simp [prolong,not_lt.mpr ht.1,not_lt.mpr ht.2]

theorem hold_inside (v : Arc) (ht : t ∈ seg) : hold v t = v t := by
  simp [hold,not_lt.mpr ht.1,not_lt.mpr ht.2]

theorem prolong_before (f v : Arc) (ht : t ≤ 0) : prolong f v t = f 0 + t • v 0 := by
  rcases ht.eq_or_lt with rfl|ht <;> simp [prolong, *]

theorem prolong_after (f v : Arc) (ht : 1 ≤ t) : prolong f v t = f 1 + (t-1) • v 1 := by
  rcases ht.eq_or_lt with h|ht
  · subst t
    simp [prolong]
  simp [prolong,ht,not_lt.mpr (zero_le_one.trans ht.le)]

theorem prolong_deriv {f v : Arc} (hf : ∀ t ∈ seg, HasDerivAt f (v t) t) (t : ℝ) :
    HasDerivAt (prolong f v) (hold v t) t := by
  have hl (s : ℝ) : HasDerivAt (fun u : ℝ => f 0 + u • v 0) (v 0) s := by
    simpa using ((hasDerivAt_id s).smul_const (v 0)).const_add (f 0)
  have hr (s : ℝ) : HasDerivAt (fun u : ℝ => f 1 + (u-1) • v 1) (v 1) s := by
    simpa using (((hasDerivAt_id s).sub_const 1).smul_const (v 1)).const_add (f 1)
  by_cases ht : t ∈ seg
  · rw [hold_inside v ht]
    have hm : HasDerivWithinAt (prolong f v) (v t) seg t :=
      (hf t ht).hasDerivWithinAt.congr_of_mem (fun _ hs => prolong_inside f v hs) ht
    by_cases h₀ : t = 0
    · subst t
      have hu : HasDerivWithinAt (prolong f v) (v 0) (Iic 0) 0 :=
        (hl 0).hasDerivWithinAt.congr_of_mem (fun _ hs => prolong_before f v hs) self_mem_Iic
      apply (hu.union hm).hasDerivAt
      filter_upwards [gt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with s hs
      exact (le_total s 0).imp id (fun h => ⟨h,hs.le⟩)
    by_cases h₁ : t = 1
    · subst t
      have hu : HasDerivWithinAt (prolong f v) (v 1) (Ici 1) 1 :=
        (hr 1).hasDerivWithinAt.congr_of_mem (fun _ hs => prolong_after f v hs) self_mem_Ici
      apply (hm.union hu).hasDerivAt
      filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with s hs
      exact (le_total s 1).imp (fun h => ⟨hs.le,h⟩) id
    exact hm.hasDerivAt (Icc_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm h₀)) (lt_of_le_of_ne ht.2 h₁))
  rcases not_and_or.mp (show ¬ (0 ≤ t ∧ t ≤ 1) from ht) with hl'|hr'
  · have h := lt_of_not_ge hl'
    rw [hold,if_pos h]
    apply (hl t).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with s hs
    exact prolong_before f v hs.le
  have h := lt_of_not_ge hr'
  rw [hold,if_neg (not_lt.mpr (zero_le_one.trans h.le)),if_pos h]
  apply (hr t).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with s hs
  exact prolong_after f v hs.le

theorem flat_acceleration {x v a : Plane} (hf : flatHalf n)
    (hx : 1/2 < ‖x‖) (hl : opticalLaw n x v a) : a = 0 := by
  have h := hl a
  rw [hf _ hx,hf.derivative hx,real_inner_self_eq_norm_sq] at h
  simp at h
  exact h

theorem SegmentRay.hold_deriv (g : SegmentRay n B) (hf : flatHalf n) (hb : 1 ≤ B) (t : ℝ) :
    HasDerivAt (hold g.v) (hold g.a t) t := by
  have h₀ : g.a 0 = 0 := flat_acceleration hf (by rw [g.first];linarith)
    (g.law 0 ⟨le_rfl,zero_le_one⟩)
  have h₁ : g.a 1 = 0 := flat_acceleration hf (by rw [g.last];linarith)
    (g.law 1 ⟨zero_le_one,le_rfl⟩)
  have he : prolong g.v g.a = hold g.v := by funext s; simp [prolong,hold,h₀,h₁]
  rw [← he]
  exact prolong_deriv g.hv t

#print axioms prolong_inside
#print axioms hold_inside
#print axioms prolong_before
#print axioms prolong_after
#print axioms prolong_deriv
#print axioms flat_acceleration
#print axioms SegmentRay.hold_deriv
end Helmholtz.Concentration.P1S5Geometry
end
