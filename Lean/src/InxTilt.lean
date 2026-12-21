import DiskBessel

/-!
# Positive-order Fourier coefficients on non-unit generating circles

Lemma 5.1, class C auxiliary proof. The parameter u dilates the two
Taylor factors by reciprocal real factors. Direct absolute summation
gives an estimate uniform over all dilations u ≥ 0. No contour shift,
large-order estimate or special function asymptotic is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real
namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Simple.CircularData

def leftArg (y u : ℝ) := -((y/2 * Real.exp (-u) : ℝ) : ℂ)
def rightArg (y u : ℝ) := ((y/2 * Real.exp u : ℝ) : ℂ)
def circle (y u t : ℝ) :=
  Complex.exp (turn t * leftArg y u + turn (-t) * rightArg y u)
def cell (y u t : ℝ) (z : ℕ × ℕ) :=
  term (turn t * leftArg y u) z.1 * term (turn (-t) * rightArg y u) z.2
def tilted (y u : ℝ) (n : ℤ) := ∑' z : Fiber n, cell y u 0 z.val

theorem phase_cell (y u t : ℝ) (z : ℕ × ℕ) :
    cell y u t z = character (-(winding z)) t • cell y u 0 z := by
  have he : turn t ^ z.1 * turn (-t) ^ z.2 = angular (-(winding z)) t := by
    unfold angular winding turn
    rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold cell term
  rw [neg_zero,turn_zero,one_mul,one_mul,mul_pow,mul_pow,← same_character,← he,smul_eq_mul]
  ring

theorem abs_cells {y u : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) (t : ℝ) :
    Summable (fun z => ‖cell y u t z‖) := by
  let k := 4*y*Real.exp u
  have hk : 0 ≤ k := by unfold k; positivity
  have hl : ‖turn t * leftArg y u‖ ≤ k/8 := by
    rw [norm_mul,turn_unit,one_mul,leftArg,norm_neg,Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_self hu)) (by positivity : 0 ≤ y/2)).trans_eq
      (by unfold k; ring)
  have hr : ‖turn (-t) * rightArg y u‖ ≤ k/8 := by
    rw [norm_mul,turn_unit,one_mul,rightArg,Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    unfold k
    exact le_of_eq (by ring)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (major_pair hk)
  intro z
  rw [cell,norm_mul,term_norm,term_norm]
  unfold major
  gcongr

theorem circle_sum {y u : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) (t : ℝ) :
    HasSum (cell y u t) (circle y u t) := by
  have hs := (abs_cells hy hu t).of_norm.hasSum
  have ht : Tendsto (fun L => ∑ z ∈ box L, cell y u t z) atTop
      (𝓝 (∑' z, cell y u t z)) := by
    have hbox : Tendsto (fun F : Finset (ℕ × ℕ) => ∑ z ∈ F, cell y u t z) atTop
        (𝓝 (∑' z, cell y u t z)) := hs
    exact hbox.comp box_exhaustive
  have hc (L : ℕ) : (∑ z ∈ box L, cell y u t z) =
      taylor (turn t * leftArg y u) L * taylor (turn (-t) * rightArg y u) L := by
    rw [box,Finset.sum_product]
    simp only [cell,taylor,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  have hm : Tendsto (fun L => ∑ z ∈ box L, cell y u t z) atTop (𝓝 (circle y u t)) := by
    simp_rw [hc]
    rw [circle,Complex.exp_add]
    exact (exp_series _).tendsto_sum_nat.mul (exp_series _).tendsto_sum_nat
  rw [← tendsto_nhds_unique ht hm]
  exact hs

theorem abs_groups {y u : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) :
    Summable (fun n => ‖tilted y u n‖) := by
  let f (z : ℕ × ℕ) := ‖cell y u 0 z‖
  let g (n : ℤ) := ∑' z : Fiber n, f z.val
  have hf (n : ℤ) : Summable (fun z : Fiber n => ‖cell y u 0 z.val‖) :=
    (abs_cells hy hu 0).comp_injective Subtype.val_injective
  have hs : HasSum (fun z : Σ n : ℤ, Fiber n => f z.2.val) (∑' z, f z) :=
    (Equiv.sigmaFiberEquiv winding).hasSum_iff.mpr (abs_cells hy hu 0).hasSum
  have hg : HasSum g (∑' z, f z) := hs.sigma (fun n => (hf n).hasSum)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => norm_tsum_le_tsum_norm (hf n)) hg.summable

theorem group_sum {y u : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) (t : ℝ) :
    HasSum (fun i => sectionMode (tilted y u) i t) (circle y u t) := by
  have hs : HasSum (fun z : Σ n : ℤ, Fiber n => cell y u t z.2.val)
      (circle y u t) :=
    (Equiv.sigmaFiberEquiv winding).hasSum_iff.mpr (circle_sum hy hu t)
  refine hs.sigma ?_
  intro n
  have he : (fun z : Fiber n => cell y u t z.val) =
      fun z : Fiber n => character (-n) t • cell y u 0 z.val := by
    funext z
    rw [phase_cell,z.property]
  change HasSum (fun z : Fiber n => cell y u t z.val) (sectionMode (tilted y u) n t)
  rw [he]
  have hf : Summable (fun z : Fiber n => ‖cell y u 0 z.val‖) :=
    (abs_cells hy hu 0).comp_injective Subtype.val_injective
  exact hf.of_norm.hasSum.const_smul (character (-n) t)

theorem cell_positive (y u : ℝ) (n j : ℕ) :
    cell y u 0 (j,j+n) = (Real.exp u : ℂ)^n * besselTerm n j y := by
  have hp : leftArg y u * rightArg y u = -(((y:ℂ)/2)^2) := by
    have he : (Real.exp (-u):ℂ) * (Real.exp u:ℂ) = 1 := by
      rw [← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one]
    unfold leftArg rightArg
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    linear_combination -(y:ℂ)^2/4 * he
  let v := -Complex.I * (Real.exp u:ℂ)
  have hc : Complex.I * v = Real.exp u := by
    unfold v
    rw [← mul_assoc,mul_neg,← sq,Complex.I_sq,neg_neg,one_mul]
  have hr : rightArg y u = Complex.I * v * ((y:ℂ)/2) := by
    rw [hc,rightArg]
    push_cast
    ring
  change term (turn 0 * leftArg y u) j * term (turn (-0) * rightArg y u) (j+n) = _
  rw [neg_zero,turn_zero,one_mul,one_mul,pair_terms hp hr,← mul_pow,hc]

theorem tilted_positive (y u : ℝ) (n : ℕ) :
    tilted y u (n:ℤ) = (Real.exp u : ℂ)^n * bessel n y := by
  rw [tilted,← (posFiber n).tsum_eq]
  change (∑' j : ℕ, cell y u 0 (j,j+n)) = _
  simp_rw [cell_positive]
  rw [tsum_mul_left] <;> rfl

theorem circle_norm {y u : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) (t : ℝ) :
    ‖circle y u t‖ ≤ Real.exp (y * Real.sinh u) := by
  have he : (turn t * leftArg y u + turn (-t) * rightArg y u).re =
      Real.cos t * (y * Real.sinh u) := by
    simp [turn_formula,leftArg,rightArg,Complex.mul_re,Complex.mul_im,Real.sinh_eq, -Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_exp]
    <;> ring
  have hs : 0 ≤ Real.sinh u := by
    rw [Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_self hu))) (by norm_num)
  rw [circle,Complex.norm_exp,he,Real.exp_le_exp]
  exact mul_le_of_le_one_left (mul_nonneg hy hs) (Real.cos_le_one _)

theorem tilted_bound {y u : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) (n : ℤ) :
    ‖tilted y u n‖ ≤ Real.exp (y * Real.sinh u) := by
  let f (t : ℝ) := character n t • circle y u t
  have he (t : ℝ) : ‖f t‖ ≤ Real.exp (y * Real.sinh u) := by
    unfold f
    rw [norm_smul,← same_character,angular,turn_unit,one_mul]
    exact circle_norm hy hu t
  have hm : (∫ t in (0:ℝ)..2*π, f t) = periodC • tilted y u n := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    exact series_projection _ _ (abs_groups hy hu) (group_sum hy hu) n
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 2*π) (f := f) (C := Real.exp (y * Real.sinh u)) (fun t _ => he t)
  have hp : 0 < 2*π := by positivity
  rw [hm,norm_smul,periodC,periodR,Complex.norm_real,Real.norm_of_nonneg hp.le] at hb
  apply le_of_mul_le_mul_left _ hp
  simpa [abs_of_pos hp,abs_of_pos Real.pi_pos,mul_comm] using hb

/-- The contour parameter is selected after the positive-kernel
integration variable. It need not be fixed across the integral. -/
theorem bessel_tilt {y u : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) (n : ℕ) :
    ‖bessel n y‖ ≤ Real.exp (y * Real.sinh u - n*u) := by
  have hb := tilted_bound hy hu (n:ℤ)
  rw [tilted_positive,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at hb
  rw [Real.exp_sub,Real.exp_nat_mul,le_div_iff₀ (by positivity),mul_comm]
  exact hb

theorem bessel_unit {y : ℝ} (hy : 0 ≤ y) (n : ℕ) : ‖bessel n y‖ ≤ 1 := by
  simpa using bessel_tilt hy (le_rfl : (0:ℝ) ≤ 0) n

#print axioms phase_cell
#print axioms abs_cells
#print axioms circle_sum
#print axioms abs_groups
#print axioms group_sum
#print axioms cell_positive
#print axioms tilted_positive
#print axioms circle_norm
#print axioms tilted_bound
#print axioms bessel_tilt
#print axioms bessel_unit

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
