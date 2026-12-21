import GeStationaryNormalPair
import CoPlanePolar

/-! main.tex 2006–2011. The probe need only be continuous and integrable.
The diagonal is included with the field convention for division by zero. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Paper.Schur
open Helmholtz.Paper.Stationary Helmholtz.Paper.Stationary.Polar
open MeasureTheory Filter Set Metric
open scoped Real

def core (R : ℝ) := (Iio R⁻¹).indicator (fun r : ℝ ↦ r⁻¹)

theorem core_nonneg (R : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ core R r := by
  by_cases h : r < R⁻¹
  · simpa [core,h] using inv_nonneg.mpr hr
  simp [core,h]

theorem core_measurable (R : ℝ) : Measurable (core R) :=
  (measurable_id.inv).indicator measurableSet_Iio

theorem core_mass {R : ℝ} (hr : 0 < R) :
    Integrable (fun x : Plane ↦ core R ‖x‖) ∧
      (∫ x : Plane, core R ‖x‖) ≤ polarFactor * R⁻¹ := by
  have ht := inv_pos.mpr hr
  obtain ⟨hi,hb⟩ := below_mass ht (show (-1:ℝ) < 0 by norm_num)
  have h (s : ℝ) (hs : 0 < s) : s * core R s ≤ R⁻¹ * below R⁻¹ 0 s := by
    by_cases hx : s < R⁻¹
    · rw [core,indicator_of_mem (mem_Iio.mpr hx),below,
        indicator_of_mem (show s ∈ Ioo 0 R⁻¹ from ⟨hs,hx⟩)]
      simp [hs.ne',hr.ne']
    · rw [core,indicator_of_notMem (mt mem_Iio.mp hx),mul_zero]
      exact mul_nonneg ht.le (below_nonneg ht _)
  obtain ⟨hf,hg⟩ := plane_polar_bound (core_measurable R)
    (fun _ h₀ ↦ core_nonneg R h₀) (hi.const_mul R⁻¹)
    (fun _ ↦ mul_nonneg ht.le (below_nonneg ht _)) h
  rw [integral_const_mul,hb] at hg
  exact ⟨hf,by simpa using hg⟩

def probeCost (A : ℝ) := Real.sqrt ((polarFactor+1)*A^2)

theorem probeCost_nonneg (A : ℝ) : 0 ≤ probeCost A := Real.sqrt_nonneg _

theorem potential_majorant {g : Plane → ℝ} {R A : ℝ} (hr : 0 < R) (ha : 0 ≤ A)
    (hc : Continuous g) (hg : Integrable g) (h₁ : (∫ x, |g x|) ≤ A*R)
    (hSup : ∀ x, |g x| ≤ A*R^3) (x : Plane) :
    Integrable (fun y ↦ |g y| / ‖x-y‖) ∧
      (∫ y, |g y| / ‖x-y‖) ≤ (polarFactor+1)*A*R^2 := by
  obtain ⟨hi,hb⟩ := core_mass hr
  have hj := hi.comp_sub_right x
  have he : (fun y ↦ |g y| / ‖x-y‖) ≤ᵐ[volume]
      (fun y ↦ A*R^3 * core R ‖y-x‖ + R*|g y|) := by
    filter_upwards with y
    rw [norm_sub_rev x y,div_eq_mul_inv]
    rcases lt_or_ge ‖y-x‖ R⁻¹ with h|h
    · rw [core,indicator_of_mem (mem_Iio.mpr h)]
      exact (mul_le_mul_of_nonneg_right (hSup y) (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
    · have hq : ‖y-x‖⁻¹ ≤ R := by
        simpa [one_div] using one_div_le_one_div_of_le (inv_pos.mpr hr) h
      rw [mul_comm |g y|]
      exact (mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (core_nonneg _ (norm_nonneg _))))
  have hm := (hj.const_mul (A*R^3)).fun_add (hg.abs.const_mul R)
  have ht : Integrable (fun y ↦ |g y| / ‖x-y‖) := by
    have hm' : Measurable (fun y ↦ |g y| / ‖x-y‖) := by fun_prop
    apply hm.mono' hm'.aestronglyMeasurable
    filter_upwards [he] with y h
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact h
  refine ⟨ht,(integral_mono_ae ht hm he).trans ?_⟩
  rw [integral_add (hj.const_mul (A*R^3)) (hg.abs.const_mul R),integral_const_mul,
    integral_const_mul,integral_sub_right_eq_self (μ:=volume) (fun z : Plane ↦ core R ‖z‖) x]
  refine (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ A*R^3))
    (mul_le_mul_of_nonneg_left h₁ hr.le)).trans_eq ?_
  field_simp
  <;> ring

theorem probe_riesz {g : Plane → ℝ} {R A : ℝ} (hr : 0 < R) (ha : 0 ≤ A)
    (hc : Continuous g) (hg : Integrable g) (h₁ : (∫ x, |g x|) ≤ A*R)
    (hSup : ∀ x, |g x| ≤ A*R^3) :
    Integrable (fun q : PairX ↦ |g q.1*g q.2|/‖q.1-q.2‖)
      ((volume : Measure Plane).prod volume) ∧
    Real.sqrt (testRiesz g) ≤ probeCost A * R^((3:ℝ)/2) := by
  let f : PairX → ℝ := fun q ↦ |g q.1*g q.2|/‖q.1-q.2‖
  let M := (polarFactor+1)*A*R^2
  have hp : 0 ≤ M := by have := polar_nonneg; unfold M; positivity
  have hm : Measurable f := by unfold f; fun_prop
  have hn (p : PairX) : 0 ≤ f p := by unfold f; positivity
  have hi (x : Plane) : Integrable (fun y ↦ f (x,y)) ∧ (∫ y, f (x,y)) ≤ |g x| *M := by
    obtain ⟨h,k⟩ := potential_majorant hr ha hc hg h₁ hSup x
    have he : (fun y ↦ f (x,y)) = fun y ↦ |g x| *(|g y|/‖x-y‖) := by
      funext y
      simp only [f,abs_mul,mul_div_assoc]
    rw [he,integral_const_mul]
    exact ⟨h.const_mul _,mul_le_mul_of_nonneg_left k (abs_nonneg _)⟩
  have hl : Integrable (fun x ↦ ∫ y, f (x,y)) := by
    apply (hg.abs.mul_const M).mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun y ↦ hn (x,y)))]
    exact (hi x).2
  have hf : Integrable f ((volume : Measure Plane).prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun x ↦ (hi x).1),?_⟩
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hn _)] using hl
  refine ⟨hf,?_⟩
  have hq : testRiesz g ≤ (polarFactor+1)*A^2*R^3 := by
    change (∫ p, f p ∂(volume : Measure Plane).prod volume) ≤ _
    rw [integral_prod _ hf]
    refine (integral_mono hl (hg.abs.mul_const M) (fun x ↦ (hi x).2)).trans ?_
    rw [integral_mul_const]
    refine (mul_le_mul_of_nonneg_right h₁ hp).trans_eq ?_
    unfold M
    ring
  refine (Real.sqrt_le_sqrt hq).trans_eq ?_
  have hp' := polar_nonneg
  rw [Real.sqrt_mul (by positivity),probeCost,Real.sqrt_eq_rpow (R^3),
    ← Real.rpow_natCast_mul hr.le]
  norm_num

#print axioms probe_riesz
end Helmholtz.Simple.Upper
end
