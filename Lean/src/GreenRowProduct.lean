import SmoothingScale

/- Lemma 4.5. From a localized resolvent estimate to a product row in
L¹. Weighted Young inequalities avoid a loss of a square root when the
L² difference is estimated in squared norms. -/
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.LocalResolvent
open Virial

open scoped ComplexConjugate
variable {R a : ℝ} {u v p q : Wave}

def productCost (u v p q : Wave) (a : ℝ) (x : Plane) : ℝ :=
  (‖(v-u) x‖^2+‖(q-p) x‖^2) + a^2 * (‖q x‖^2+‖u x‖^2)

theorem young_cost {X Y Z W : ℝ} (a : ℝ) :
    2*a*(X*Y+Z*W) ≤ (X^2+W^2)+a^2*(Y^2+Z^2) := by
  linarith [sq_nonneg (X-a*Y),sq_nonneg (W-a*Z)]

theorem cost_integrable (hu : squareOn R u) (hv : squareOn R v)
    (hp : squareOn R p) (hq : squareOn R q) (a : ℝ) :
    Integrable (productCost u v p q a) (diskMeasure R) :=
  (((hv.sub hu).2).add (hq.sub hp).2).add ((hq.2.add hu.2).const_mul _)

theorem cost_integral (hu : squareOn R u) (hv : squareOn R v)
    (hp : squareOn R p) (hq : squareOn R q) (a : ℝ) :
    (∫ x, productCost u v p q a x ∂diskMeasure R) =
      (mass R (v-u)+mass R (q-p)) + a^2*(mass R q+mass R u) := by
  unfold productCost mass
  have h₁ : Integrable (fun x => ‖(v-u) x‖^2 + ‖(q-p) x‖^2) (diskMeasure R) :=
    (hv.sub hu).2.add (hq.sub hp).2
  have h₂ : Integrable (fun x => a^2 * (‖q x‖^2 + ‖u x‖^2)) (diskMeasure R) :=
    (hq.2.add hu.2).const_mul _
  rw [integral_add h₁ h₂,
    integral_add (hv.sub hu).2 (hq.sub hp).2,integral_const_mul,integral_add hq.2 hu.2]

theorem product_row_estimate (ha : 0 < a)
    (hu : squareOn R u) (hv : squareOn R v) (hp : squareOn R p) (hq : squareOn R q)
    (h₁ : mass R (v-u) ≤ 4*a^2*mass R u)
    (h₂ : mass R (q-p) ≤ 4*a^2*mass R p)
    (h₃ : mass R q ≤ 4*mass R p)
    {f : Plane → ℝ} (hf : AEStronglyMeasurable f (diskMeasure R)) (hn : ∀ x, 0 ≤ f x)
    (hb : ∀ x, f x ≤ ‖(v-u) x‖*‖q x‖ + ‖u x‖*‖(q-p) x‖) :
    Integrable f (diskMeasure R) ∧
      (∫ x, f x ∂diskMeasure R) ≤ 4*a*(mass R u+mass R p) := by
  have hpos : 0 < 2*a := by positivity
  have hle (x : Plane) : 2*a*f x ≤ productCost u v p q a x :=
    (mul_le_mul_of_nonneg_left (hb x) hpos.le).trans (young_cost a)
  have hi : Integrable f (diskMeasure R) := by
    apply ((cost_integrable hu hv hp hq a).div_const (2*a)).mono' hf
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (hn x)]
    exact (le_div_iff₀ hpos).mpr (by rw [mul_comm]; exact hle x)
  refine ⟨hi,?_⟩
  have hh : (∫ x, 2*a*f x ∂diskMeasure R) ≤
      ∫ x, productCost u v p q a x ∂diskMeasure R :=
    integral_mono (hi.const_mul _) (cost_integrable hu hv hp hq a) hle
  rw [integral_const_mul,cost_integral hu hv hp hq] at hh
  apply le_of_mul_le_mul_left _ hpos
  linarith [mul_le_mul_of_nonneg_left h₃ (sq_nonneg a),
    mul_nonneg (sq_nonneg a) (mass_nonneg R u)]

theorem conjugate_gap (u v p q : ℂ) :
    ‖v*conj q-u*conj p‖ ≤ ‖v-u‖*‖q‖ + ‖u‖*‖q-p‖ := by
  have he : v*conj q-u*conj p = (v-u)*conj q + u*conj (q-p) := by
    rw [map_sub]
    ring
  rw [he]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj])

theorem imaginary_gap (u v p q : ℂ) :
    |v.im*q.im-u.im*p.im| ≤ ‖v-u‖*‖q‖ + ‖u‖*‖q-p‖ := by
  have he : v.im*q.im-u.im*p.im = (v-u).im*q.im + u.im*(q-p).im := by
    simp only [Complex.sub_im]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add
    (mul_le_mul (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _) (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _) (abs_nonneg _) (norm_nonneg _))

#print axioms young_cost
#print axioms cost_integrable
#print axioms cost_integral
#print axioms product_row_estimate
#print axioms conjugate_gap
#print axioms imaginary_gap
end Helmholtz.Concentration.LocalResolvent
end
