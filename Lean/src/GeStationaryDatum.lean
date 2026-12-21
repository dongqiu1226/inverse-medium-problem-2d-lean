import GeStationaryWeight

/-!
Lemma 5.7, lines 1905–1910. Classification C.
Multiply the given L² datum by the capped entry weight. The
pointwise lower bound gives coercivity of the incoming pairing.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary.Polar
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {b c : ℝ}

theorem weighted_datum (hc : 0 < c) (hc' : c ≤ 1) (z : InData b) :
    ∃ g : InData b, (∀ᵐ q ∂incomingMeasure b, g q = weight c q*z q) ∧
      ‖z‖^2 ≤ inner ℝ z g := by
  let H := fun q ↦ weight c q*z q
  have hm : Measurable H := (weight_meas c).mul (Lp.stronglyMeasurable z).measurable
  have hi : MemLp H 2 (incomingMeasure b) := by
    refine ((Lp.memLp z).const_mul ((c^2)⁻¹)).of_le hm.aestronglyMeasurable ?_
    filter_upwards with q
    have hh := cap_bounds hc hc' (1-q.2^2)
    change ‖weight c q*z q‖ ≤ ‖(c^2)⁻¹*z q‖
    simp only [norm_mul,Real.norm_eq_abs]
    rw [abs_of_nonneg (zero_le_one.trans (weight_ge c q))]
    exact mul_le_mul_of_nonneg_right (hh.2.trans (le_abs_self _)) (by positivity)
  let g : InData b := hi.toLp H
  have he : ∀ᵐ q ∂incomingMeasure b, g q = weight c q*z q := hi.coeFn_toLp
  refine ⟨g,he,?_⟩
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
  have hi' (u : InData b) : Integrable (fun q ↦ inner ℝ (z q) (u q)) (incomingMeasure b) := by
    have hm' : AEStronglyMeasurable (fun q ↦ inner ℝ (z q) (u q)) (incomingMeasure b) := by
      simp only [Real.inner_apply]
      exact ((Lp.stronglyMeasurable z).measurable.mul
        (Lp.stronglyMeasurable u).measurable).aestronglyMeasurable
    refine (((Lp.memLp z).norm.integrable_sq).add (Lp.memLp u).norm.integrable_sq).mono' hm' ?_
    filter_upwards with q
    simp only [Pi.add_apply,Real.inner_apply,Real.norm_eq_abs,abs_mul]
    nlinarith [sq_nonneg (|z q|-|u q|),sq_nonneg |z q|,sq_nonneg |u q|]
  apply integral_mono_ae (hi' z) (hi' g)
  filter_upwards [he] with q hq
  rw [Real.inner_apply,Real.inner_apply,hq]
  nlinarith [mul_le_mul_of_nonneg_right (weight_ge c q) (sq_nonneg (z q))]

def oneRow (F : Optics) (c : ℝ) (v : Contrast) (x : Plane) (e : Bool) (z : Plane) :=
  density F c e (x,z) * (source v z / F.jacobi (x,z))

theorem row_meas {F : Optics} {R : ℝ} (h : Geometry F R c) (v : Contrast)
    (x : Plane) (e : Bool) : Measurable (oneRow F c v x e) := by
  have hm : Measurable (fun z : Plane ↦ (x,z)) := measurable_const.prodMk measurable_id
  exact ((density_meas h e).comp hm).mul ((source_meas v).div (h.2.2.1.comp hm))

theorem row_integrable {F : Optics} {R : ℝ} (h : Geometry F R c) {v : Contrast}
    {x : Plane} (hi : Integrable (fun z ↦ source v z / F.jacobi (x,z)) volume) (e : Bool) :
    Integrable (oneRow F c v x e) volume := by
  refine (hi.abs.const_mul ((c^2)⁻¹)).mono' (row_meas h v x e).aestronglyMeasurable ?_
  filter_upwards with z
  have hh : density F c e (x,z) ∈ Icc (1:ℝ) ((c^2)⁻¹) := cap_bounds h.1 h.2.1 _
  rw [Real.norm_eq_abs,oneRow,abs_mul,abs_of_nonneg (zero_le_one.trans hh.1)]
  exact mul_le_mul_of_nonneg_right hh.2 (abs_nonneg _)

#print axioms weighted_datum
#print axioms row_meas
#print axioms row_integrable
end Helmholtz.Paper.Stationary.Polar
end
