import WFB0Action
import RayMinimum

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Set MeasureTheory Metric Helmholtz.Concentration.Virial
open scoped RealInnerProductSpace

/-- Local data along a single affine trajectory. No optimality input. -/
structure AffineArc (m : Plane → ℝ) (X P : ℝ → Plane) (d : ℝ) : Prop where
  curve : path (X 0) (X 1) X
  momentum : ContinuousOn P seg
  speed : ∀ t ∈ seg, ‖velocity X t‖ ≤ 1
  energy : ∀ t ∈ seg, d^2 = m (X t) * ‖velocity X t‖^2
  law : ∀ t ∈ Ioo (0:ℝ) 1, P t = m (X t) • velocity X t ∧
    ∃ D, HasDerivAt P D t ∧ ∀ b : Plane,
      2 * ⟪D,b⟫ = fderiv ℝ m (X t) b * ‖velocity X t‖^2

structure FlatOnDisk (m : Plane → ℝ) : Prop where
  cont : ContinuousOn m K
  lower : ∀ y ∈ K, 1/2 ≤ m y
  lip : ∀ x ∈ K, ∀ y ∈ K, |m y - m x| ≤ ‖y-x‖ / 1024
  rem : ∀ x ∈ K, ∀ y ∈ K, |m y - m x - fderiv ℝ m x (y-x)| ≤ ‖y-x‖^2 / 1024

variable {m : Plane → ℝ} {X P γ : ℝ → Plane} {s : ℝ → ℝ} {d L t q : ℝ}

def surplus (X P γ : ℝ → Plane) (s : ℝ → ℝ) (d L t : ℝ) :=
  let b := γ t - X (s t)
  (L^2-d^2)*s t - (2*⟪P (s t),b⟫ - s t*⟪b,b⟫/16)

theorem surplus_step (hm : FlatOnDisk m) (h : AffineArc m X P d)
    (hγ : path (X 0) (X 1) γ) (ht : t ∈ Ioo (0:ℝ) 1)
    (hs : s t ∈ Ioo (0:ℝ) 1) (hq : 0 < q) (hs' : HasDerivAt s q t)
    (hc : cost m γ t ≤ L*q) :
    ∃ r, HasDerivAt (surplus X P γ s d L) r t ∧ 0 ≤ r := by
  let v := velocity X (s t)
  let b := fun u => γ u - X (s u)
  let w := q⁻¹ • velocity γ t - v
  have hu : s t ∈ seg := Ioo_subset_Icc_self hs
  have hx := h.curve.2.2.2 hu
  have hy := hγ.2.2.2 (Ioo_subset_Icc_self ht)
  obtain ⟨hp,D,hD,hforce⟩ := h.law _ hs
  have hr := (abs_le.mp (hm.rem _ hx _ hy)).1
  have hv : ‖v‖ ≤ 1 := h.speed _ hu
  have hR : 2 * ⟪D,b t⟫ ≤ (m (γ t)-m (X (s t))) * ‖v‖^2 + ‖b t‖^2/1024 := by
    rw [hforce]
    change -(‖b t‖^2/1024) ≤ m (γ t) - m (X (s t)) - fderiv ℝ m (X (s t)) (b t) at hr
    change fderiv ℝ m (X (s t)) (b t) * ‖v‖^2 ≤ _
    linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg ‖v‖),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg ‖b t‖)]
  have he : m (γ t) * ‖v+w‖^2 ≤ L^2 := by
    have hm' : 0 ≤ m (γ t) := by linarith [hm.lower _ hy]
    have heq : v+w = q⁻¹ • velocity γ t := by unfold w; abel
    rw [heq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow]
    have hh := pow_le_pow_left₀ (cost_nonnegative m γ t) hc 2
    rw [cost,mul_pow,Real.sq_sqrt hm',mul_pow] at hh
    field_simp
    nlinarith only [hh]
  have ha := (action_bound (w := w) hu (hm.lower _ hy) hv hp (h.energy _ hu)
    (hm.lip _ hx _ hy) hR).trans he
  have hb : HasDerivAt b (q • w) t := by
    have hw : q • w = velocity γ t - q • v := by
      rw [show w = q⁻¹ • velocity γ t - v from rfl,
        smul_sub,smul_inv_smul₀ hq.ne']
    rw [hw]
    exact (interior_velocity hγ ht).sub ((interior_velocity h.curve hs).scomp t hs')
  refine ⟨_,(hs'.const_mul (L^2-d^2)).sub
    ((((hD.scomp t hs').inner ℝ hb).const_mul 2).sub ((hs'.mul (hb.inner ℝ hb)).div_const 16)),?_⟩
  simp only [Function.comp_apply,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  linarith only [mul_le_mul_of_nonneg_left ha hq.le]

#print axioms surplus_step
end Helmholtz.Concentration.BTwo.Ge
end
