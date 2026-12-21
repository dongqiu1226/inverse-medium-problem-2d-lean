import CnCompactTime

/-!
Appendix A, lines 2699 and 2703–2724. Compactness for approximate integral curves. The supremum bound concerns the right hand side alone. The error enters through its primitive and need not be pointwise small.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Trace

def corrected (z : State) (F : ℝ → State) (s : ℝ) := z + prim F s

structure Defect (Z F : ℕ → ℝ → State) (B : ℝ) : Prop where
  positive : 0 < B
  initial : ∀ n, ‖Z n 0‖ ≤ B
  cont : ∀ n, Continuous (F n)
  speed : ∀ n t, ‖F n t‖ ≤ B
  remainder : ∀ R : ℝ, 0 ≤ R → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ R →
      ‖Z n t-corrected (Z n 0) (F n) t‖ ≤ ε

variable {Z F : ℕ → ℝ → State} {B : ℝ}

theorem short_integral {f : ℝ → State} (hc : Continuous f) (hs : ∀ t, ‖f t‖ ≤ B)
    {s t : ℝ} (hle : t ≤ s) : ‖∫ u in t..s, f u‖ ≤ B*(s-t) := by
  apply le_trans (b := ∫ u in t..s, ‖f u‖)
  · rw [intervalIntegral.integral_of_le hle,intervalIntegral.integral_of_le hle]
    exact norm_integral_le_integral_norm _
  · apply (intervalIntegral.integral_mono_on hle (hc.norm.intervalIntegrable _ _)
      intervalIntegrable_const (fun u _ ↦ hs u)).trans_eq
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]

theorem corrected_speed {f : ℝ → State} (hc : Continuous f) (hs : ∀ t, ‖f t‖ ≤ B)
    (z : State) : Speed (corrected z f) B := by
  intro s t
  rw [corrected,corrected,add_sub_add_left_eq_sub,← integral_prim hc]
  rcases le_total t s with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact short_integral hc hs h
  · rw [intervalIntegral.integral_symm,norm_neg,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact short_integral hc hs h

theorem Defect.compact (h : Defect Z F B) :
    ∃ (σ : ℕ → ℕ) (z : ℝ → State), StrictMono σ ∧ Continuous z ∧
      UniformTime (fun i ↦ Z (σ i)) z := by
  let U := fun i ↦ corrected (Z i 0) (F i)
  have hu (i : ℕ) : ‖U i 0‖ ≤ B := by
    simpa only [U,corrected,prim,intervalIntegral.integral_same,add_zero] using h.initial i
  obtain ⟨σ,z,hs,hz,he⟩ := ascoli h.positive
    (fun i ↦ corrected_speed (h.cont i) (h.speed i) (Z i 0)) hu
  exact ⟨σ,z,hs,hz,time_stability he
    (fun R hR ε hε ↦ hs.tendsto_atTop.eventually (h.remainder R hR ε hε))⟩

theorem Defect.restrict (h : Defect Z F B) {σ : ℕ → ℕ} (hs : StrictMono σ) :
    Defect (fun i ↦ Z (σ i)) (fun i ↦ F (σ i)) B :=
  ⟨h.positive,fun i ↦ h.initial _,fun i ↦ h.cont _,fun i ↦ h.speed _,
    fun R hR ε hε ↦ hs.tendsto_atTop.eventually (h.remainder R hR ε hε)⟩

theorem Defect.primitive (h : Defect Z F B) {f : ℝ → State}
    (hf : ∀ s, Tendsto (fun i ↦ F i s) atTop (𝓝 (f s))) (t : ℝ) :
    Tendsto (fun i ↦ prim (F i) t) atTop (𝓝 (prim f t)) := by
  have ha (a b : ℝ) : Tendsto (fun i ↦ ∫ s in Ioc a b, F i s) atTop
      (𝓝 (∫ s in Ioc a b, f s)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun i ↦ (h.cont i).aestronglyMeasurable) (integrable_const _)
      (fun i ↦ Eventually.of_forall (h.speed i)) (Eventually.of_forall hf)
  unfold prim
  rcases le_total 0 t with ht|ht
  · simpa only [intervalIntegral.integral_of_le ht] using ha 0 t
  · have he (g : ℝ → State) : (∫ s in (0:ℝ)..t, g s) = -(∫ s in Ioc t 0, g s) := by
      rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le ht]
    simp_rw [he]
    exact (ha t 0).neg

theorem Defect.limit (h : Defect Z F B) {z f : ℝ → State} (hz : UniformTime Z z)
    (hf : ∀ s, Tendsto (fun i ↦ F i s) atTop (𝓝 (f s))) (t : ℝ) :
    z t = z 0 + prim f t := by
  have he := (hz.evaluate 0).add (h.primitive hf t)
  have hh : Tendsto (fun i ↦ Z i t - corrected (Z i 0) (F i) t) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h.remainder |t| (abs_nonneg _) (ε/2) (half_pos hε)] with i hi
    rw [dist_zero_right]
    exact (hi t le_rfl).trans_lt (half_lt_self hε)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hz.evaluate t).sub he) hh)

#print axioms short_integral
#print axioms corrected_speed
#print axioms Defect.compact
#print axioms Defect.restrict
#print axioms Defect.primitive
#print axioms Defect.limit

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
