import P1S5Prolong

/-!
Class C. Lemma 5.9, source/main.tex 3221–3226.
Convexity of the squared radius for the extended curve follows
before proving the geodesic equation outside the time interval.
It ensures that both continuations remain in the flat region.
-/
noncomputable section
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation Set Metric Filter MeasureTheory

open scoped Topology NNReal ENNReal ContDiff
set_option maxHeartbeats 1400000


variable {n : Medium} {B e t : ℝ}

theorem SegmentRay.outside_zero (g : SegmentRay n B) (hf : flatHalf n)
    (hb : 1 ≤ B) (ht : t ∉ seg) : hold g.a t = 0 := by
  unfold hold
  split
  · exact flat_acceleration hf (by rw [g.first];linarith) (g.law 0 ⟨le_rfl,zero_le_one⟩)
  split
  · exact flat_acceleration hf (by rw [g.last];linarith) (g.law 1 ⟨zero_le_one,le_rfl⟩)
  exact (ht ⟨by linarith,by linarith⟩).elim

theorem SegmentRay.prolong_sign (g : SegmentRay n B) (hn : closeTwo n e)
    (he : e ≤ 1/2) (hf : flatHalf n) (hb : 1 ≤ B) (t : ℝ) :
    0 ≤ inner ℝ (hold g.a t) (prolong g.x g.v t) + ‖hold g.v t‖^2 := by
  by_cases ht : t ∈ seg
  · rw [hold_inside g.a ht,prolong_inside _ _ ht,hold_inside g.v ht]
    by_cases h : 1/2 < ‖g.x t‖
    · rw [flat_acceleration hf h (g.law t ht),inner_zero_left,zero_add]
      positivity
    have hd := euler_bound hn he (g.law t ht)
    have hr : ‖g.x t‖ ≤ 1/2 := le_of_not_gt h
    have hx := (abs_real_inner_le_norm (g.a t) (g.x t)).trans
      (mul_le_mul hd hr (norm_nonneg _) (by have := hn.sign; positivity))
    have hm := (abs_le.mp hx).1
    nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg ‖g.v t‖)]
  rw [g.outside_zero hf hb ht,inner_zero_left,zero_add]
  positivity

theorem SegmentRay.prolong_convex (g : SegmentRay n B) (hn : closeTwo n e)
    (he : e ≤ 1/2) (hf : flatHalf n) (hb : 1 ≤ B) :
    ConvexOn ℝ univ (fun t => ‖prolong g.x g.v t‖^2) := by
  let x := prolong g.x g.v
  let v := hold g.v
  let a := hold g.a
  let d (t : ℝ) := 2*inner ℝ (v t) (x t)
  have hx (t : ℝ) : HasDerivAt x (v t) t := prolong_deriv g.hx t
  have hv (t : ℝ) : HasDerivAt v (a t) t := g.hold_deriv hf hb t
  have hd (t : ℝ) : HasDerivAt (fun s => ‖x s‖^2) (d t) t := by
    have heq : (fun s => ‖x s‖^2) = fun s => inner ℝ (x s) (x s) :=
      funext fun _ => (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    simpa only [d,real_inner_comm (x t),two_mul] using (hx t).inner ℝ (hx t)
  have ha (t : ℝ) : HasDerivAt d (2*(inner ℝ (a t) (x t) + ‖v t‖^2)) t := by
    simpa only [d,real_inner_self_eq_norm_sq,add_comm] using! ((hv t).inner ℝ (hx t)).const_mul 2
  have hc : Differentiable ℝ (fun t => ‖x t‖^2) := fun t => (hd t).differentiableAt
  have hc' : Differentiable ℝ d := fun t => (ha t).differentiableAt
  have heq : deriv (fun t => ‖x t‖^2) = d := funext fun t => (hd t).deriv
  change ConvexOn ℝ univ (fun t => ‖x t‖^2)
  apply convexOn_of_deriv2_nonneg convex_univ hc.continuous.continuousOn hc.differentiableOn
  · rw [heq]
    exact hc'.differentiableOn
  intro z _
  change 0 ≤ deriv (deriv (fun t => ‖x t‖^2)) z
  rw [heq,(ha z).deriv]
  exact mul_nonneg (by norm_num) (g.prolong_sign hn he hf hb z)

theorem SegmentRay.prolong_exterior (g : SegmentRay n B) (hn : closeTwo n e)
    (he : e ≤ 1/2) (hf : flatHalf n) (hb : 1 ≤ B) (ht : t ∉ seg) :
    1/2 < ‖prolong g.x g.v t‖ := by
  have hc := g.prolong_convex hn he hf hb
  have h₀ : ‖prolong g.x g.v 0‖^2 = B^2 := by rw [prolong_inside _ _ (show (0:ℝ) ∈ seg from ⟨le_rfl,zero_le_one⟩),g.first]
  have h₁ : ‖prolong g.x g.v 1‖^2 = B^2 := by rw [prolong_inside _ _ (show (1:ℝ) ∈ seg from ⟨zero_le_one,le_rfl⟩),g.last]
  have hh : B^2 ≤ ‖prolong g.x g.v t‖^2 := by
    rcases not_and_or.mp (show ¬ (0 ≤ t ∧ t ≤ 1) from ht) with hl|hr
    · exact h₀.ge.trans (hc.le_left_of_right_le'' (mem_univ _) (mem_univ _)
        (lt_of_not_ge hl).le zero_lt_one (h₁.trans h₀.symm).le)
    exact h₁.ge.trans (hc.le_right_of_left_le'' (mem_univ _) (mem_univ _)
      zero_lt_one (lt_of_not_ge hr).le (h₀.trans h₁.symm).le)
  nlinarith [norm_nonneg (prolong g.x g.v t)]

def SegmentRay.extend (g : SegmentRay n B) (hn : closeTwo n e)
    (he : e ≤ 1/2) (hf : flatHalf n) (hb : 1 ≤ B) : Ray n where
  x := prolong g.x g.v
  v := hold g.v
  a := hold g.a
  len := g.len
  hx := prolong_deriv g.hx
  hv := g.hold_deriv hf hb
  law := by
    intro t
    by_cases ht : t ∈ seg
    · rw [prolong_inside _ _ ht,hold_inside _ ht,hold_inside _ ht]
      exact g.law t ht
    intro u
    rw [hf.derivative (g.prolong_exterior hn he hf hb ht),g.outside_zero hf hb ht]
    simp
  speed := by
    intro t
    by_cases ht : t ∈ seg
    · rw [prolong_inside _ _ ht,hold_inside _ ht]
      exact g.speed t ht
    rw [hf _ (g.prolong_exterior hn he hf hb ht)]
    unfold hold
    split
    · have h := g.speed 0 ⟨le_rfl,zero_le_one⟩
      rwa [hf (g.x 0) (by rw [g.first];linarith)] at h
    split
    · have h := g.speed 1 ⟨zero_le_one,le_rfl⟩
      rwa [hf (g.x 1) (by rw [g.last];linarith)] at h
    exact (ht ⟨by linarith,by linarith⟩).elim

#print axioms SegmentRay.outside_zero
#print axioms SegmentRay.prolong_sign
#print axioms SegmentRay.prolong_convex
#print axioms SegmentRay.prolong_exterior
#print axioms SegmentRay.extend
end Helmholtz.Concentration.P1S5Geometry
end
