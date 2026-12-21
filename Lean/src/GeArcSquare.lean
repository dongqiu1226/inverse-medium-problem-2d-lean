import GeArcLeading

/-!
Lemma 5.6, lines 1843–1845. Classification C.
The error of the complex field is propagated through its squared norm.
The estimate uses no positivity assumption on the real amplitude.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def squarePrice (D M : ℝ) := D*(3*D + 6*rootPi*M) + 2*Real.pi*M^2

variable {M D a v κ s k : ℝ} {z u : ℂ}

theorem squarePrice_pos (hd : 0 < D) (hm : 0 ≤ M) : 0 < squarePrice D M := by
  have ht := rootPi_pos
  unfold squarePrice
  positivity

theorem norm_product (z u : ℂ) :
    |‖z‖^2 - ‖u‖^2| ≤ ‖z-u‖*(‖z-u‖+2*‖u‖) := by
  have hh : ‖z‖ ≤ ‖z-u‖+‖u‖ := by simpa using norm_add_le (z-u) u
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),mul_comm (‖z‖+‖u‖)]
  exact mul_le_mul (abs_norm_sub_norm_le z u) (by linarith)
    (by positivity) (by positivity)

theorem square_compare (hk : 1 ≤ |κ|) (hs : 0 < s) (hK : 1 ≤ k)
    (hd : 0 ≤ D) (ha : |a| ≤ 2*M) (hv : |v| ≤ M)
    (he : ‖z - approximation κ a v‖ ≤ D*width |κ| * reduced |κ| s k) :
    |‖z‖^2 - (2*Real.pi/|κ|)*a^2| ≤ squarePrice D M*budget |κ| s k := by
  have hl := zero_lt_one.trans_le hk
  have hw := width_pos hl
  have h₁ := (reduced_bounds hk hs hK).2.1
  have hh := approximation_norm hk ha hv
  have h₂ := he.trans (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hd hw.le))
  have hu := (norm_product z (approximation κ a v)).trans (mul_le_mul he
    (add_le_add h₂ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)))
    (by positivity) ((norm_nonneg _).trans he))
  have ht := no_cross_error hk hs hK a hv
  calc
    _ = |(‖z‖^2 - ‖approximation κ a v‖^2) +
          (‖approximation κ a v‖^2 - (2*Real.pi/|κ|)*a^2)| := by rw [sub_add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hu ht).trans_eq
      (by rw [budget_eq hl,squarePrice]; ring))

theorem rotation_transfer (hu : ‖u‖ = 1) (hk : 1 ≤ |κ|) (hs : 0 < s) (hK : 1 ≤ k)
    (hd : 0 ≤ D) (ha : |a| ≤ 2*M) (hv : |v| ≤ M)
    (he : ‖z - u*approximation κ a v‖ ≤ D*width |κ| * reduced |κ| s k) :
    |‖z‖^2 - (2*Real.pi/|κ|)*a^2| ≤ squarePrice D M*budget |κ| s k := by
  have ht : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hx : ‖z/u - approximation κ a v‖ ≤ D*width |κ| * reduced |κ| s k := by
    rw [show z/u - approximation κ a v = (z-u*approximation κ a v)/u by field_simp <;> ring,
      norm_div,hu,div_one]
    exact he
  simpa only [norm_div,hu,div_one] using square_compare hk hs hK hd ha hv hx

#print axioms squarePrice_pos
#print axioms norm_product
#print axioms square_compare
#print axioms rotation_transfer
end Helmholtz.Simple.FiniteMorse.RealArc
end
