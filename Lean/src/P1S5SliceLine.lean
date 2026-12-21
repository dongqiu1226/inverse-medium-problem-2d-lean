import Helmholtz.P1S5HalfPlane
import Helmholtz.P1S5Decay
import P1S5Slopes

/-!
Class C. Lemma 5.9, source/main.tex 3131–3142.
Differentiating in the intercept preserves the forbidden half-line.
The proof uses the cone profile's original decay on all derivatives.
-/
noncomputable section
namespace Helmholtz.P1S5Slice
open Helmholtz.Concentration Helmholtz.P1S5Cone MeasureTheory Real Filter Set
open scoped Topology
set_option maxHeartbeats 1350000

def row (G : Plane → ℂ) (v : ℝ) (k : ℕ) (y x : ℝ) :=
  test G (upVec k) (line v y x)

variable {G : Plane → ℂ} {v c s B : ℝ} {k D : ℕ}

theorem row_cont (hg : ContDiff ℝ D G) (hk : k < D) (v y : ℝ) :
    Continuous (row G v k y) := by
  have ht : Continuous (test G (upVec k)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hh : DifferentiableAt ℝ (iteratedFDeriv ℝ k G) p :=
      hg.differentiable_iteratedFDeriv (by exact_mod_cast hk) p
    exact (hh.continuousMultilinear_apply_const (upVec k)).continuousAt
  exact ht.comp ((line_cont v).comp (continuous_const.prodMk continuous_id))

theorem row_bound (hg : Radius G D B) (hb : 0 ≤ B) (hk : k ≤ D) (v y x : ℝ) :
    ‖row G v k y x‖ ≤ B*2^k*((1+|x|)^D)⁻¹ := by
  have he := radius_bound hg hk (v:=upVec k) (fun _ => up_norm) (line v y x)
  rw [mul_right_comm] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change ((1+|x|+|-v*x+y|)^D)⁻¹ ≤ _
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (abs_nonneg _)) D)

theorem row_decay (hg : ConeDecay G c D) (hk : k < D) (v y : ℝ) :
    Decays D (row G v k y) := by
  obtain ⟨_,hc,B,hB,hr⟩ := hg
  exact ⟨row_cont hc hk v y,B*2^k,by positivity,row_bound hr hB.le hk.le v y⟩

theorem line_deriv (v y x : ℝ) :
    HasDerivAt (fun t => line v t x) ((1:ℝ) • up) y := by
  have he : (fun t => line v t x) = fun t => line v 0 x + t • up := by
    funext t
    ext i
    fin_cases i
    · change x = x + t*(0:ℝ)
      ring
    change -v*x+t = -v*x+0+t*(1:ℝ)
    ring
  rw [he]
  exact ((hasDerivAt_id' y).smul_const up).const_add _

theorem row_deriv (hg : ContDiff ℝ D G) (hk : k < D) (v y x : ℝ) :
    HasDerivAt (fun t => row G v k t x) (row G v (k+1) y x) y := by
  have hv : (Fin.cons up (upVec k) : Fin (k+1) → Plane) = upVec (k+1) := by
    funext i
    cases i using Fin.cases <;> simp [upVec]
  have ht := along_test hg hk (line_deriv v y x) (upVec k)
  rw [hv,one_smul] at ht
  exact ht

#print axioms row_cont
#print axioms row_bound
#print axioms row_decay
#print axioms line_deriv
#print axioms row_deriv
end Helmholtz.P1S5Slice
end
