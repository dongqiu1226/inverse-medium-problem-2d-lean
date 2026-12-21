import Helmholtz.P1S5Average
import Helmholtz.P1S5ContinuousGraph

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
Uniform spatial two-jets and continuity in the parameter at each
fixed pair of distinct points suffice for continuous H¹ lifts.
-/
noncomputable section
namespace Helmholtz.P1S5Window
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel Helmholtz.P1S5Gain
open Helmholtz.P1S5Polar MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1200000

variable {A : Type*} [MetricSpace A] {s L : ℝ} {B : A → Plane → Plane → ℝ}

theorem joint {F : A → Plane → ℝ} (hf : ∀ a x, Bounded L (F a) x)
    (hc : ∀ y, Continuous (fun a => F a y)) :
    Continuous (fun p : A × Plane => F p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have h (q : A × Plane) : ‖F q.1 q.2-F q.1 p.2‖ ≤ L * ‖q.2-p.2‖ :=
    (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hf q.1 x).1.differentiableAt (by simp)) (fun x _ => (hf q.1 x).first)
      (mem_univ _) (mem_univ _)
  have ht : Tendsto (fun q : A × Plane => L * ‖q.2-p.2‖) (𝓝 p) (𝓝 0) := by
    simpa using (show Continuous (fun q : A × Plane => L * ‖q.2-p.2‖) by fun_prop).tendsto p
  have hd : Tendsto (fun q : A × Plane => F q.1 q.2 - F q.1 p.2) (𝓝 p) (𝓝 0) :=
    squeeze_zero_norm h ht
  have he := hd.add (((hc p.2).comp continuous_fst).tendsto p)
  simpa [ContinuousAt,Function.comp_def] using he

theorem Held.confined (hs : ∀ a z, z ≠ 0 → Confined s (B a z)) (a : A) :
    Confined s (familyAvg s B a) := by
  intro y hy
  unfold familyAvg avg
  apply integral_eq_zero_of_ae
  filter_upwards [nonzero] with z hz
  simp [hs a z hz y hy]

theorem Held.graph [CompactSpace A] (h : Held L B) (hp : 0 < s)
    (hs : ∀ a z, z ≠ 0 → Confined s (B a z)) :
    ∃ N : A → State, Continuous N ∧ ∀ a, ∃ v : Contrast,
      ⇑v =ᵐ[volume] familyAvg s B a ∧ HOneCoordinate v (N a) := by
  let R := (∫ z, cap s z)*L
  have hl : R ≤ max 1 R := le_max_right _ _
  refine continuous_graph hp (le_max_left 1 R) (Held.confined hs) (h.continuous s) ?_ ?_
  · intro a
    refine ⟨fun x => ((h.small s a).1 x).trans hl,?_⟩
    intro j x t ht
    exact ((h.small s a).2 _ _ _ ht).trans (mul_le_mul_of_nonneg_right hl ht.le)
  intro a j x t ht
  exact (h.second s a j x t ht).trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))

#print axioms joint
#print axioms Held.confined
#print axioms Held.graph
end Helmholtz.P1S5Window
end
