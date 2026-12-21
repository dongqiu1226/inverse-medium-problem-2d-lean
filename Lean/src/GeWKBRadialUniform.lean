import GeWKBRadialError

/-!
Lemma 5.2, lines 1504–1507 and 1526. Classification C.
Only the fixed positive lower collar radius enters the quantified
constants. In particular, no angular or source parameter enters.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

variable {H : Cylinder} {a r k : ℝ}

theorem collar_radial (hH : TwoOrders H) (ha : 0 < a) :
    ∃ M K : ℝ, 0 < M ∧ 1 ≤ K ∧ ∀ k : ℝ, K ≤ k → ∀ r : ℝ, a ≤ r →
      ‖flatRay k r - freeRay H k r‖ ≤ M/k^2 ∧
      ‖deriv (flatRay k) r - deriv (freeRay H k) r‖ ≤ M/k := by
  obtain ⟨C,T,hc,ht,h⟩ := hH.2
  have hp := flatPrincipal_pos ha
  refine ⟨(C+1)*(flatPrincipal a/a^2),max 1 (T/a),by positivity,le_max_left _ _,?_⟩
  intro k hk r hr
  have hk₀ := zero_lt_one.trans_le ((le_max_left _ _).trans hk)
  have hr₀ := ha.trans_le hr
  have ht' : T ≤ k*r := ((div_le_iff₀ ha).mp ((le_max_right _ _).trans hk)).trans
    (mul_le_mul_of_nonneg_left hr hk₀.le)
  have hu := geometry_decrease ha hr
  have hv := flatPrincipal_pos hr₀
  constructor
  · exact (free_value hk₀ hr₀ (h 0 zero_le_one _ ht')).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul (by linarith : C ≤ C+1) hu (by positivity) (by positivity))
        (sq_nonneg _))
  · exact (free_slope hH hk₀ hr₀ (h 1 le_rfl _ ht')).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity)) hk₀.le)

theorem radial_composition {f : ℝ → ℂ} {u : ScalarField} {x : Plane}
    (hf : DifferentiableAt ℝ f (u x)) (hu : DifferentiableAt ℝ u x) (i : Fin 2) :
    dirOne (f ∘ u) x i = ((dirOne u x i : ℝ) : ℂ) * deriv f (u x) := by
  have hd := hf.hasDerivAt.hasFDerivAt.comp x hu.hasFDerivAt
  rw [dirOne,hd.fderiv]
  simp [dirOne,Complex.real_smul]

def radialDist (y : Plane) : ScalarField := fun z ↦ ‖z-y‖

theorem dist_first {x y : Plane} (hx : 0 < ‖x-y‖) :
    DifferentiableAt ℝ (radialDist y) x := by
  have hh : DifferentiableAt ℝ (fun z : Plane ↦ z-y) x := by fun_prop
  exact hh.norm ℝ (norm_pos_iff.mp hx)

#print axioms collar_radial
#print axioms radial_composition
#print axioms dist_first
end Helmholtz.Paper.WKB
end
