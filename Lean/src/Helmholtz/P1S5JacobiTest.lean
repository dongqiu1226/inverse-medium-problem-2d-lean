import Helmholtz.P1S5KernelTest
import Helmholtz.P1S5HeldCoords
import Helmholtz.P1S5AverageGraph

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
For each test, construct the continuous family of H¹ lifts from
pointwise continuity of the optical area coefficients off the diagonal.
No continuity of any derivative in the medium is needed.
-/
noncomputable section
namespace Helmholtz.P1S5Polar
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Window Helmholtz.P1S5Gain MeasureTheory Set Metric
open scoped ContDiff
set_option maxHeartbeats 1300000

variable {A : Type*} [MetricSpace A] {s r c B : ℝ}
    {G : A → Coeffs} {f : Plane → ℝ}

def VariableArea (s : ℝ) (G : A → Coeffs) : Prop :=
  ∀ p : Joint, p.1 ≠ p.2 → ‖p.1‖ ≤ s → ‖p.2‖ ≤ s →
    Continuous (fun a => (G a).D (coords p) * (G a).J (coords p))

def fixedTest (hs : 1 < s) (f : Plane → ℝ) (G : A → Coeffs) (a : A) (z : Plane) :=
  inverseTest hs f (G a) ∘ held z

omit [MetricSpace A] in
theorem fixed_confined (hs : 1 < s) (a : A) (z : Plane) (hz : z ≠ 0) :
    Confined s (fixedTest hs f G a z) := by
  intro y hy
  have hd : disk hs y = 0 := (disk hs).zero_of_le_dist (by simpa [disk] using hy)
  rw [fixedTest,Function.comp_apply,held_coords,inverseTest,amplitude,
    endpoint_coords _ (held_distinct hz _)]
  simp [hd]

theorem fixed_cont (hs : 1 < s) (hr : r < s) (hc : 0 < c)
    (hg : ∀ a, (G a).OnDisk s c B) (ha : VariableArea s G)
    (ht : tsupport f ⊆ ball (0:Plane) r) (z y : Plane) (hz : z ≠ 0) :
    Continuous (fun a => fixedTest hs f G a z y) := by
  let p : Joint := (y-z,y)
  have hp : p.1 ≠ p.2 := held_distinct hz y
  have he (a : A) : fixedTest hs f G a z y = inverseTest hs f (G a) (coords p) := by
    rw [fixedTest,Function.comp_apply,held_coords]
  simp_rw [he]
  by_cases h : s < ‖p.1‖ ∨ s < ‖p.2‖
  · have h₀ (a : A) : inverseTest hs f (G a) (coords p) = 0 :=
      (inverseTest_off hs hr ht _ hp h).eq_of_nhds
    simp_rw [h₀]
    exact continuous_const
  push Not at h
  simp only [inverseTest,← div_mul_eq_div_div]
  refine continuous_const.div (ha p hp h.1 h.2) ?_
  intro a
  have hh := hg a p hp h.1 h.2
  exact mul_ne_zero (hc.trans_le hh.hd).ne' (hc.trans_le hh.hj).ne'

theorem fixed_held (hs : 1 < s) (hr : r < s) (hc : 0 < c)
    (hg : ∀ a, (G a).OnDisk s c B) (ha : VariableArea s G)
    (hf : ContDiff ℝ ∞ f) (ht : tsupport f ⊆ ball (0:Plane) r) :
    ∃ L : ℝ, Held L (fixedTest hs f G) := by
  obtain ⟨M,hM,hu⟩ := inverseTest_bound hs hr B hc hf ht
  have hb (a : A) (z : Plane) (hz : z ≠ 0) (y : Plane) :
      Bounded (2*M) (fixedTest hs f G a z) y := by
    apply held_bound
    rw [held_coords]
    exact hu _ (hg a) _ (held_distinct hz _)
  refine ⟨2*M,hb,?_,fun z hz => joint (fun a => hb a z hz) (fun y =>
    fixed_cont hs hr hc hg ha ht z y hz)⟩
  intro a y
  apply Measurable.aestronglyMeasurable
  refine measurable_of_continuousOn_compl_singleton 0 ?_
  intro z hz
  have hz' : z ≠ 0 := hz
  have h : ContinuousAt (fun w => held w y) z := by
    unfold held
    fun_prop (disch:=exact (norm_ne_zero_iff.mpr hz'))
  have hd : ContinuousAt (inverseTest hs f (G a)) (held z y) := by
    rw [held_coords]
    exact (hu _ (hg a) _ (held_distinct hz' _)).1.continuousAt
  exact (hd.comp (f:=fun w => held w y) h).continuousWithinAt

theorem jacobi_graph [CompactSpace A] (hs : 1 < s) (hr : r < s) (hc : 0 < c)
    (hg : ∀ a, (G a).OnDisk s c B) (ha : VariableArea s G)
    (hf : ContDiff ℝ ∞ f) (ht : tsupport f ⊆ ball (0:Plane) r) :
    ∃ N : A → State, Continuous N ∧ ∀ a, ∃ v : Contrast,
      ⇑v =ᵐ[volume] familyAvg s (fixedTest hs f G) a ∧ HOneCoordinate v (N a) := by
  obtain ⟨L,hL⟩ := fixed_held hs hr hc hg ha hf ht
  exact hL.graph (zero_lt_one.trans hs) (fixed_confined hs)

#print axioms fixed_confined
#print axioms fixed_cont
#print axioms fixed_held
#print axioms jacobi_graph
end Helmholtz.P1S5Polar
end
