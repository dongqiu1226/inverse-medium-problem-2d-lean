import P1S5SliceLine
import Helmholtz.P1S5Rational

/-!
Class C. Lemma 5.9, source/main.tex 3131–3142.
An exact change of variable on the open semicircle. The endpoints
are null for Lebesgue measure. No pointwise decay at infinity
is needed by this change of variable.
-/
noncomputable section
namespace Helmholtz.P1S5Slice
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair Helmholtz.P1S5Cone
open MeasureTheory Real Set
set_option maxHeartbeats 1500000

variable {h : ℝ} {D k : ℕ} {G : Plane → ℂ}

theorem change_angle (hh : 0 < h) (g : ℝ → ℂ) :
    (∫ t in -(π/2)..π/2, g t) =
    ∫ x : ℝ, (h*cos (arctan (h*x))^2) • g (arctan (h*x)) := by
  let f := fun x : ℝ => arctan (h*x)
  have he : f '' univ = Ioo (-(π/2)) (π/2) := by
    ext t
    constructor
    · rintro ⟨x,_,rfl⟩
      exact arctan_mem_Ioo _
    intro ht
    refine ⟨tan t/h,mem_univ _,?_⟩
    unfold f
    rw [mul_div_cancel₀ _ hh.ne',arctan_tan ht.1 ht.2]
  have hm : MonotoneOn f univ :=
    fun x _ y _ hxy => arctan_mono (mul_le_mul_of_nonneg_left hxy hh.le)
  have hd (x : ℝ) (_ : x ∈ univ) :
      HasDerivWithinAt f (h*cos (arctan (h*x))^2) univ x := by
    rw [cos_sq_arctan,mul_comm]
    exact (((hasDerivAt_arctan (h*x)).comp x
      ((hasDerivAt_id' x).const_mul h)).congr_deriv (by rw [mul_one])).hasDerivWithinAt
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos] : -(π/2) ≤ π/2),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,← he,
    integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ hd hm,
    setIntegral_univ]

theorem graph_value (hh : 0 < h) (z : Plane) (x : ℝ) :
    graph h z (arctan (h*x)) = line (z 0) (z 1/h) x := by
  rw [graph_formula hh z (cos_arctan_pos _).ne',tan_arctan,inv_mul_cancel_left₀ hh.ne']
  ext i
  fin_cases i
  · change 0 + x * (1:ℝ) = x
    ring
  change z 1/h + x*(-z 0) = -z 0*x + z 1/h
  ring

theorem angular_formula (hg : ContDiff ℝ D G) (hk : k ≤ D) (hh : 0 < h)
    (z : Plane) (s κ m : ℝ) (n : ℕ) :
    (∫ t in -(π/2)..π/2, osc (s*n) t * atPoint (generator G κ h m) k z t) =
    (Complex.I * ((κ*h^m:ℝ):ℂ) * (h:ℂ) * ((h:ℂ)⁻¹)^k) *
      ∫ x, angleWeight s h k n x * row G (z 0) k (z 1/h) x := by
  rw [change_angle hh,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold atPoint row angleWeight
  rw [p_jet hg hk,← graph,graph_value hh]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,secant,Complex.ofReal_inv]
  ring

#print axioms change_angle
#print axioms graph_value
#print axioms angular_formula
end Helmholtz.P1S5Slice
end
