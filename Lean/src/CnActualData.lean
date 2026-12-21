import CnOutside

/-!
Lemma 2.3, lines 142–165 and 530–532. Track the same forward map, incidence, and total solution for the near and far measurements. The asymptotic threshold may depend on the incidence.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison


abbrev TotalField := Plane → ℝ → ℂ
abbrev MatrixField := ℝ → ℝ → ℂ

def scatter (k : ℝ) (u : TotalField) (α : ℝ) : Field := fun x ↦ u x α-inc k α x
def boundary (k : ℝ) (u : TotalField) : MatrixField :=
  fun β α ↦ sectionAt (scatter k u α) 1 β

def Observes (F : Forward) (n : Medium) (k : ℝ) (u : TotalField) :=
  Continuous (Function.uncurry u) ∧
  ∀ α : ℝ, OutgoingSolution n k α (fun x ↦ u x α) ∧
    Pattern k (scatter k u α) (fun β ↦ F n k β α)

def nearError (k : ℝ) (u v : TotalField) :=
  Real.sqrt (∫ z : ℝ × ℝ, ‖boundary k u z.1 z.2-boundary k v z.1 z.2‖^2 ∂ν.prod ν)

variable {F : Forward} {n m : Medium} {k : ℝ} {u v : TotalField}

theorem incident_joint (k : ℝ) : Continuous (fun p : Plane × ℝ ↦ inc k p.2 p.1) := by
  unfold inc turn projection
  fun_prop

theorem scatter_cont (hu : Continuous (Function.uncurry u)) (k : ℝ) :
    Continuous (fun p : Plane × ℝ ↦ scatter k u p.2 p.1) :=
  hu.sub (incident_joint k)

theorem section_joint (hu : Continuous (Function.uncurry u)) (k r : ℝ) :
    Continuous (fun z : ℝ × ℝ ↦ sectionAt (scatter k u z.2) r z.1) :=
  (scatter_cont hu k).comp (((continuous_const (y := r)).smul
    (axis_smooth.continuous.comp continuous_fst)).prodMk continuous_snd)

theorem Observes.exterior (h : Observes F n k u) (hf : ∀ x, 1 < ‖x‖ → n x = 1)
    (α : ℝ) : Exterior k 1 (scatter k u α) :=
  scattered_exterior hf (h.2 α).1

theorem Observes.far_measurable (h : Observes F n k u) :
    Measurable (Function.uncurry (F n k)) := by
  let U := fun (j : ℕ) (z : ℝ × ℝ) ↦ extractTrace k (scatter k u z.2) j z.1
  have hi (j : ℕ) : Continuous (U j) := continuous_const.mul (section_joint h.1 k j)
  have ht : Tendsto U atTop (𝓝 (Function.uncurry (F n k))) := by
    apply tendsto_pi_nhds.mpr
    intro z
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have he := uniform_trace (h.2 z.2).2 hε
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually he] with i hh
    rw [dist_eq_norm]
    exact hh z.1
  exact measurable_of_tendsto_metrizable (fun i ↦ (hi i).measurable) ht

theorem Observes.far_slice (h : Observes F n k u) (α : ℝ) :
    Continuous (fun β ↦ F n k β α) := by
  have hc : Continuous (scatter k u α) :=
    (scatter_cont h.1 k).comp (continuous_id.prodMk continuous_const)
  exact far_cont (h.2 α).2 hc

theorem Observes.near_slice (h : Observes F n k u) (α : ℝ) :
    Continuous (fun β ↦ boundary k u β α) :=
  by
    have hc : Continuous (fun β : ℝ => (β,α)) := continuous_id.prodMk continuous_const
    have hj := (section_joint h.1 k 1).comp hc
    simpa only [Function.comp_def, boundary] using hj

theorem Observes.near_square (h : Observes F n k u) (q : Observes F m k v) :
    Integrable (fun z : ℝ × ℝ ↦ ‖boundary k u z.1 z.2-boundary k v z.1 z.2‖^2)
      (ν.prod ν) := by
  have hc := ((section_joint h.1 k 1).sub (section_joint q.1 k 1)).norm.pow 2
  have hs := (isCompact_Icc (a := (0:ℝ)) (b := 2*π)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 2*π))
  unfold ν
  rw [Measure.prod_restrict]
  exact (hc.continuousOn.integrableOn_compact hs).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

#print axioms incident_joint
#print axioms scatter_cont
#print axioms section_joint
#print axioms Observes.exterior
#print axioms Observes.far_measurable
#print axioms Observes.far_slice
#print axioms Observes.near_slice
#print axioms Observes.near_square

end Helmholtz.Direct.Comparison
end
