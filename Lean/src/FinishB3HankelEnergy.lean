import FinishB3HankelRate

/-! An energy inequality at infinity for the differentiated pair.
Multiplication by t³ absorbs the singular first-order term. The
preliminary t^(-5/2) bound suffices at the upper endpoint. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Shell.Orders
open Helmholtz.Radial (Profile)
open Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {H : Profile} {F : ℝ → ℂ} {j : ℕ} {t T A : ℝ}

theorem skew (z : ℂ) : inner ℝ z (Complex.I*z) = 0 := by
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  simp [Complex.mul_re,Complex.mul_im,mul_comm] <;> ring

theorem balance (t : ℝ) (x y f : ℂ) :
    inner ℝ x (lhs x y) + inner ℝ y (rhs t x y f) =
      inner ℝ y f - t⁻¹ * ‖y‖^2 := by
  have hr : u t * y = t⁻¹ • y := by rw [u,Complex.real_smul]
  rw [lhs,rhs,neg_mul,hr]
  simp only [inner_add_right,inner_sub_right,inner_neg_right,real_inner_smul_right,
    skew,real_inner_self_eq_norm_sq,real_inner_comm y x]
  ring

def charge (A : ℝ) (X Y : ℝ → ℂ) (t : ℝ) :=
  t^3*(‖X t‖^2+‖Y t‖^2) - A^2*(t⁻¹)^4

def slope (A t : ℝ) (x y f : ℂ) :=
  3*t^2*(‖x‖^2+‖y‖^2) + 2*t^3*(inner ℝ y f - t⁻¹*‖y‖^2) + 4*A^2/t^5

theorem Law.charge_deriv (h : Law H j F) (ht : 0 < t) (A : ℝ) :
    HasDerivAt (charge A (X H j) (Y H j))
      (slope A t (X H j t) (Y H j t) (F t)) t := by
  obtain ⟨hx,hy⟩ := h t ht
  have h₁ := ((hasDerivAt_id' t).pow 3).mul (hx.norm_sq.add hy.norm_sq)
  have h₂ := (((hasDerivAt_id' t).inv ht.ne').pow 4).const_mul (A^2)
  convert! h₁.sub h₂ using 1
  rw [slope,← balance t (X H j t)]
  norm_num
  <;> field_simp
  <;> ring

theorem slope_nonneg (ht : 0 < t) (x y f : ℂ)
    (hf : ‖f‖ ≤ A/(Real.sqrt t*t^4)) : 0 ≤ slope A t x y f := by
  have he : t^4*‖f‖^2 ≤ A^2/t^5 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf 2)
      (show 0 ≤ t^4 by positivity)).trans_eq ?_
    rw [div_pow,mul_pow,Real.sq_sqrt ht.le]
    field_simp <;> ring
  have hid : slope A t x y f =
      3*t^2*‖x‖^2 + t^2*‖y+t • f‖^2 + (A^2/t^5-t^4*‖f‖^2) + 3*A^2/t^5 := by
    rw [slope,norm_add_sq_real,norm_smul,Real.norm_of_nonneg ht.le,real_inner_smul_right]
    field_simp
    <;> ring
  rw [hid]
  have h₀ := sub_nonneg.mpr he
  positivity

theorem Law.monotone (h : Law H j F) (hT : 0 < T)
    (hf : ∀ t ≥ T, ‖F t‖ ≤ A/(Real.sqrt t*t^4)) :
    MonotoneOn (charge A (X H j) (Y H j)) (Ici T) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun t ht => (h.charge_deriv (hT.trans_le ht) A).continuousAt.continuousWithinAt
  · exact fun t ht =>
      (h.charge_deriv (hT.trans_le (interior_subset ht)) A).differentiableAt.differentiableWithinAt
  intro t ht
  have hp := hT.trans_le (show T ≤ t from interior_subset ht)
  rw [(h.charge_deriv hp A).deriv]
  exact slope_nonneg hp _ _ _ (hf t (interior_subset ht))

theorem decay_bound {x y : ℝ → ℂ} {B C : ℝ} (ht : 0 < t)
    (hx : ‖x t‖ ≤ B/(Real.sqrt t*t^2)) (hy : ‖y t‖ ≤ C/(Real.sqrt t*t^2)) :
    charge A x y t ≤ (B^2+C^2)*(t⁻¹)^2 := by
  refine (sub_le_self _ (by positivity : 0 ≤ A^2*(t⁻¹)^4)).trans ?_
  have hh := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2)
    (pow_le_pow_left₀ (norm_nonneg _) hy 2)
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ t^3)).trans_eq ?_
  rw [div_pow,div_pow,mul_pow,Real.sq_sqrt ht.le]
  field_simp
  <;> ring

theorem improve (ht : 0 < t) (hA : 0 ≤ A) {x y : ℝ → ℂ}
    (he : charge A x y t ≤ 0) :
    ‖x t‖ ≤ A/(Real.sqrt t*t^3) ∧ ‖y t‖ ≤ A/(Real.sqrt t*t^3) := by
  have h₁ : ‖x t‖^2+‖y t‖^2 ≤ (A/(Real.sqrt t*t^3))^2 := by
    have hh := sub_nonpos.mp he
    refine ((le_div_iff₀' (show 0 < t^3 by positivity)).mpr hh).trans_eq ?_
    rw [div_pow,mul_pow,Real.sq_sqrt ht.le]
    field_simp <;> ring
  have hp : 0 ≤ A/(Real.sqrt t*t^3) := by positivity
  exact ⟨le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans h₁) hp,
    le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans h₁) hp⟩

theorem Law.sharpen (h : Law H j F) (hx : Rate 2 (X H j)) (hy : Rate 2 (Y H j))
    (hf : Rate 4 F) : Rate 3 (X H j) ∧ Rate 3 (Y H j) := by
  obtain ⟨A,hA,h₀⟩ := hf
  obtain ⟨B,_,hb⟩ := hx
  obtain ⟨C,_,hc⟩ := hy
  obtain ⟨T,hT⟩ := eventually_atTop.1 (h₀.and (eventually_gt_atTop 0))
  have hT' := (hT T le_rfl).2
  have hm := h.monotone hT' (fun t ht => (hT t ht).1)
  have hu : ∀ᶠ t in atTop,
      ‖X H j t‖ ≤ A/(Real.sqrt t*t^3) ∧ ‖Y H j t‖ ≤ A/(Real.sqrt t*t^3) := by
    filter_upwards [eventually_ge_atTop T] with t ht
    apply improve (hT t ht).2 hA
    have hh : Tendsto (fun s : ℝ => (B^2+C^2)*(s⁻¹)^2) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero : Tendsto (fun s : ℝ => s⁻¹) atTop
        (𝓝 0)).pow 2).const_mul (B^2+C^2)
    apply ge_of_tendsto hh
    filter_upwards [hb,hc,eventually_ge_atTop t] with s hs hs' hts
    exact (hm ht (ht.trans hts) hts).trans (decay_bound (hT s (ht.trans hts)).2 hs hs')
  exact ⟨⟨A,hA,hu.mono fun _ h => h.1⟩,A,hA,hu.mono fun _ h => h.2⟩

#print axioms Law.sharpen
end Helmholtz.Simple.Upper.Defect.Shell.Orders
end
