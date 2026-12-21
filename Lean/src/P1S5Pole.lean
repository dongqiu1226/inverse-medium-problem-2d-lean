import P1S5Slopes

/-!
Class C. Lemma 5.9, source/main.tex 3072–3081.
Pole bounds. Two spare powers of the angular weight ensure a genuine
zero derivative at every vertical direction.
-/
noncomputable section
namespace Helmholtz.P1S5Cone
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair Real Set
open scoped Topology
set_option maxHeartbeats 1450000

def W (h : ℝ) (z : Plane) (θ : ℝ) := lineWeight h θ (intercept z θ)
def decay (s D : ℕ) (h : ℝ) (z : Plane) (θ : ℝ) :=
  if cos θ = 0 then 0 else W h z θ ^ (1+2*s) / W h z θ ^ D

variable {h θ : ℝ} {z : Plane} {s D : ℕ}

theorem W_eq (hh : 0 < h) (z : Plane) (θ : ℝ) :
    1+|(graph h z θ) 0|+|(graph h z θ) 1| = W h z θ := by
  change 1+|tan θ/h|+|intercept z θ/(h*cos θ)| = _
  rw [abs_div,abs_div,abs_mul,abs_of_pos hh]
  rfl

theorem W_bounds (hh : h ∈ Ioc 0 1) (hc : cos θ ≠ 0) (z : Plane) :
    1 ≤ W h z θ ∧ |secant θ| ≤ W h z θ ∧ |tan θ| ≤ W h z θ := by
  have hp := hh.1
  have ht : 1+|tan θ| ≤ W h z θ := by
    unfold W lineWeight
    refine (add_le_add_right (le_div_iff₀ hp |>.mpr
      (mul_le_of_le_one_right (abs_nonneg _) hh.2)) _).trans
      (le_add_of_nonneg_right (by positivity))
  refine ⟨(weight_basic (p:=intercept z θ) hp hc).1,?_,
    (le_add_of_nonneg_left zero_le_one).trans ht⟩
  refine le_trans ?_ ht
  rw [secant,abs_inv,tan_eq_sin_div_cos,abs_div,← one_div]
  have he : 1 ≤ |cos θ| + |sin θ| := by
    nlinarith [abs_nonneg (cos θ),abs_nonneg (sin θ),mul_nonneg (abs_nonneg (cos θ))
      (abs_nonneg (sin θ)),sq_abs (cos θ),sq_abs (sin θ),sin_sq_add_cos_sq θ]
  have hn := abs_pos.mpr hc
  field_simp
  linarith

theorem decay_nonneg (hh : 0 < h) (s D : ℕ) (z : Plane) (θ : ℝ) :
    0 ≤ decay s D h z θ := by
  unfold decay
  split
  · exact le_rfl
  rename_i hc
  have hw : 0 < W h z θ := zero_lt_one.trans_le
    (weight_basic (p:=intercept z θ) hh hc).1
  positivity

theorem pole_bound (hh : h ∈ Ioc 0 1) (hs : 1+2*s+2 ≤ D)
    (z : Plane) (θ : ℝ) : decay s D h z θ ≤ |cos θ|^2 := by
  unfold decay
  split
  · positivity
  rename_i hc
  obtain ⟨hw,he,_⟩ := W_bounds hh hc z
  have hp := zero_lt_one.trans_le hw
  have hq : (W h z θ)⁻¹ ≤ |cos θ| := by
    rw [secant,abs_inv] at he
    simpa using (one_div_le_one_div_of_le (inv_pos.mpr (abs_pos.mpr hc)) he)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hq 2)
  rw [inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ hw hs

theorem vertical_deriv {f : ℝ → ℂ} {C : ℝ} (hc : cos θ = 0) (hC : 0 ≤ C)
    (hb : ∀ t, ‖f t‖ ≤ C*|cos t|^2) : HasDerivAt f 0 θ := by
  have he : f θ = 0 := norm_le_zero_iff.mp (by simpa [hc] using hb θ)
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hu : Continuous (fun t : ℝ => C*|t-θ|) := by fun_prop
  filter_upwards [hu.continuousAt.eventually (gt_mem_nhds
    (show C*|θ-θ| < ε by simpa using hε))] with t ht
  simp only [he,smul_zero,sub_zero,Real.norm_eq_abs]
  have hs : |cos t| ≤ |t-θ| := by simpa [hc] using abs_cos_sub_cos_le t θ
  refine (hb t).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hs 2) hC).trans ?_)
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt ht) (abs_nonneg _)

#print axioms W_eq
#print axioms W_bounds
#print axioms decay_nonneg
#print axioms pole_bound
#print axioms vertical_deriv
end Helmholtz.P1S5Cone
end
