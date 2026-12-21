import ConvexArrival

/-!
Appendix A. A convex rounding of the positive part obtained by two
ordinary integrals of a nonnegative smooth bump. Only a constant is
added to the outer branch. Consequently the Hessian and its margin
are unchanged there.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Shortening.Rounding

def bump : ContDiffBump (0:ℝ) where
  rIn := 1/2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def density (s : ℝ) := (bump s)^2
def primitive (g : ℝ → ℝ) (s : ℝ) := ∫ t in (-1:ℝ)..s, g t
def mass := primitive density 1
def fraction (s : ℝ) := primitive density s / mass
def phi := primitive fraction
def shift := phi 1 - 1

theorem density_cont : Continuous density := bump.continuous.pow 2

theorem density_nonneg (s : ℝ) : 0 ≤ density s := sq_nonneg _

theorem density_flat {s : ℝ} (hs : |s| ≤ 1/2) : density s = 1 := by
  have h : s ∈ Metric.closedBall (0:ℝ) bump.rIn := by
    change s ∈ Metric.closedBall (0:ℝ) (1/2)
    simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hs
  rw [density,bump.one_of_mem_closedBall h,one_pow]

theorem density_off {s : ℝ} (hs : 1 ≤ |s|) : density s = 0 := by
  have h : bump.rOut ≤ dist s 0 := by
    change 1 ≤ dist s 0
    simpa only [dist_zero_right,Real.norm_eq_abs] using hs
  rw [density,bump.zero_of_le_dist h]
  norm_num

theorem mass_positive : 0 < mass := by
  have hi := density_cont.intervalIntegrable (μ := volume)
  have he : (∫ s in (-(1/2):ℝ)..1/2, density s) = 1 := by
    have he₀ : (∫ s in (-(1/2):ℝ)..1/2, density s) =
        ∫ _s in (-(1/2):ℝ)..1/2, (1:ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (by norm_num : (-(1/2):ℝ) ≤ 1/2)] at hs
      exact density_flat (abs_le.mpr hs)
    rw [he₀,intervalIntegral.integral_const,smul_eq_mul]
    norm_num
  unfold mass primitive
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) (-(1/2))) (hi (-(1/2)) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-(1/2)) (1/2)) (hi (1/2) 1),he]
  have h₁ := intervalIntegral.integral_nonneg_of_forall (μ := volume)
    (by norm_num : (-1:ℝ) ≤ -(1/2)) density_nonneg
  have h₂ := intervalIntegral.integral_nonneg_of_forall (μ := volume)
    (by norm_num : (1/2:ℝ) ≤ 1) density_nonneg
  linarith

theorem deriv_primitive {g : ℝ → ℝ} (hg : Continuous g) (s : ℝ) :
    HasDerivAt (primitive g) (g s) s :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

theorem fraction_deriv (s : ℝ) : HasDerivAt fraction (density s / mass) s :=
  (deriv_primitive density_cont s).div_const _

theorem fraction_cont : Continuous fraction :=
  continuous_iff_continuousAt.mpr fun s => (fraction_deriv s).continuousAt

theorem phi_deriv (s : ℝ) : HasDerivAt phi (fraction s) s :=
  deriv_primitive fraction_cont s

theorem primitive_flat {g : ℝ → ℝ} (hg : Continuous g) {a b v : ℝ} (ha : a ≤ b)
    (hf : ∀ t ∈ Icc a b, g t = v) :
    primitive g b - primitive g a = (b-a)*v := by
  have hi := hg.intervalIntegrable (μ := volume)
  have he : (∫ s in a..b, g s) = ∫ _s in a..b, v := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ha] at hx
    exact hf x hx
  unfold primitive
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) a) (hi a b),
    add_sub_cancel_left, he,intervalIntegral.integral_const,smul_eq_mul]

theorem fraction_left {s : ℝ} (hs : s ≤ -1) : fraction s = 0 := by
  have h := primitive_flat density_cont hs (v := 0) (fun x hx =>
    density_off (by linarith [hx.2, neg_le_abs x]))
  have hz : primitive density (-1) = 0 := by simp [primitive]
  have he : primitive density s = 0 := by linarith
  rw [fraction,he,zero_div]

theorem fraction_right {s : ℝ} (hs : 1 ≤ s) : fraction s = 1 := by
  have h := primitive_flat density_cont hs (v := 0) (fun x hx =>
    density_off (hx.1.trans (le_abs_self _)))
  have he : primitive density s = mass := by unfold mass; linarith
  rw [fraction,he,div_self mass_positive.ne']

theorem fraction_bounds (s : ℝ) : 0 ≤ fraction s ∧ fraction s ≤ 1 := by
  rcases le_total s (-1) with h | h
  · simp only [fraction_left h,le_refl,zero_le_one,and_self]
  rcases le_total 1 s with h' | h'
  · simp only [fraction_right h',le_refl,zero_le_one,and_self]
  have hi := density_cont.intervalIntegrable (μ := volume)
  have h₀ : 0 ≤ primitive density s :=
    intervalIntegral.integral_nonneg_of_forall h density_nonneg
  have h₁ : primitive density s ≤ mass := by
    unfold mass primitive
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) s) (hi s 1)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall h' density_nonneg)
  exact ⟨div_nonneg h₀ mass_positive.le,(div_le_iff₀ mass_positive).mpr (by simpa using h₁)⟩

theorem phi_left {s : ℝ} (hs : s ≤ -1) : phi s = 0 := by
  have h := primitive_flat fraction_cont hs (v := 0) (fun x hx => fraction_left hx.2)
  have hz : primitive fraction (-1) = 0 := by simp [primitive]
  unfold phi
  linarith

theorem phi_right {s : ℝ} (hs : 1 ≤ s) : phi s = s + shift := by
  have h := primitive_flat fraction_cont hs (v := 1) (fun x hx => fraction_right hx.1)
  unfold shift phi
  linarith

def cap (ε s : ℝ) := ε*phi (s/ε)
def slopeAt (ε s : ℝ) := fraction (s/ε)
def secondAt (ε s : ℝ) := density (s/ε) / mass / ε

theorem cap_deriv {ε : ℝ} (he : 0 < ε) (s : ℝ) :
    HasDerivAt (cap ε) (slopeAt ε s) s := by
  convert! ((phi_deriv (s/ε)).comp s ((hasDerivAt_id' s).div_const ε)).const_mul ε
    using 1 <;> simp only [cap,slopeAt,Function.comp_def] <;> field_simp

theorem slope_deriv (ε s : ℝ) :
    HasDerivAt (slopeAt ε) (secondAt ε s) s := by
  convert! (fraction_deriv (s/ε)).comp s ((hasDerivAt_id' s).div_const ε)
    using 1 <;> simp only [slopeAt,secondAt,Function.comp_def] <;> ring

theorem second_nonneg {ε : ℝ} (he : 0 < ε) (s : ℝ) : 0 ≤ secondAt ε s :=
  div_nonneg (div_nonneg (density_nonneg _) mass_positive.le) he.le

theorem cap_in {ε s : ℝ} (he : 0 < ε) (h : s ≤ -ε) : cap ε s = 0 := by
  rw [cap,phi_left ((div_le_iff₀ he).mpr (by linarith)),mul_zero]

theorem cap_out {ε s : ℝ} (he : 0 < ε) (h : ε ≤ s) : cap ε s = s + ε*shift := by
  rw [cap,phi_right ((le_div_iff₀ he).mpr (by linarith))]
  field_simp
  <;> ring

#print axioms density_cont
#print axioms density_nonneg
#print axioms density_flat
#print axioms density_off
#print axioms mass_positive
#print axioms deriv_primitive
#print axioms fraction_deriv
#print axioms fraction_cont
#print axioms phi_deriv
#print axioms primitive_flat
#print axioms fraction_left
#print axioms fraction_right
#print axioms fraction_bounds
#print axioms phi_left
#print axioms phi_right
#print axioms cap_deriv
#print axioms slope_deriv
#print axioms second_nonneg
#print axioms cap_in
#print axioms cap_out

end Helmholtz.Concentration.Shortening.Rounding
end
