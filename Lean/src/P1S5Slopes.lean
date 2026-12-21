import CoExcludedJets
import Helmholtz.P1S5Direction

/-!
Class C. Lemma 5.9, source/main.tex 3011–3018, 3072–3081.
Explicit derivative along the graph p = z⋅d⊥. Only real scalar
differentiation is used. At a vertical line every p-derivative is zero.
-/
noncomputable section
namespace Helmholtz.P1S5Cone
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair Real
open scoped Topology
set_option maxHeartbeats 1550000

def secant (θ : ℝ) := (cos θ)⁻¹
def graph (h : ℝ) (z : Plane) (θ : ℝ) := slopePair h θ (intercept z θ)

variable {D n : ℕ} {G : Plane → ℂ} {h θ : ℝ}

theorem secant_hasDerivAt (hc : cos θ ≠ 0) :
    HasDerivAt secant (secant θ*tan θ) θ := by
  rw [tan_eq_sin_div_cos]
  have hh := (hasDerivAt_cos θ).inv hc
  simpa [secant,div_eq_mul_inv,pow_two,mul_assoc,mul_comm,mul_left_comm] using! hh

theorem tan_hasDerivAt (hc : cos θ ≠ 0) :
    HasDerivAt tan (secant θ^2) θ := by
  simpa [secant] using hasDerivAt_tan hc

theorem p_path (h θ p : ℝ) :
    HasDerivAt (slopePair h θ) ((h⁻¹*secant θ) • up) p := by
  have he : slopePair h θ =
      fun t => (!₂[tan θ/h,0] : Plane) + (t*(h⁻¹*secant θ)) • up := by
    funext t
    ext i
    fin_cases i
    · change tan θ/h = tan θ/h + _ * (0:ℝ)
      ring
    change t/(h*cos θ) = 0 + _ * (1:ℝ)
    simp [secant,div_eq_mul_inv,mul_comm]
  rw [he]
  simpa only [one_mul] using
    ((((hasDerivAt_id' p).mul_const (h⁻¹*secant θ)).smul_const up).const_add
      (!₂[tan θ/h,0] : Plane))

theorem graph_formula (hh : 0 < h) (z : Plane) (hc : cos θ ≠ 0) :
    graph h z θ = (!₂[0,z 1/h] : Plane) + (h⁻¹*tan θ) • along z := by
  ext i
  fin_cases i
  · change tan θ/h = 0 + h⁻¹*tan θ * (1:ℝ)
    ring
  change (z 1*cos θ-z 0*sin θ)/(h*cos θ) = z 1/h + h⁻¹*tan θ * (-z 0)
  rw [tan_eq_sin_div_cos]
  field_simp
  ring

theorem graph_path (hh : 0 < h) (z : Plane) (hc : cos θ ≠ 0) :
    HasDerivAt (graph h z) ((h⁻¹*secant θ^2) • along z) θ := by
  have he := (((tan_hasDerivAt hc).const_mul h⁻¹).smul_const (along z)).const_add
    (!₂[0,z 1/h] : Plane)
  apply he.congr_of_eventuallyEq
  filter_upwards [continuous_cos.continuousAt.eventually_ne hc] with u hu
  exact graph_formula hh z hu

def upVec (n : ℕ) : Fin n → Plane := fun _ => up

theorem p_jet (hG : ContDiff ℝ D G) (hn : n ≤ D) (κ h m θ p : ℝ) :
    iteratedDeriv n (generator G κ h m θ) p =
      (Complex.I * ((κ*h^m:ℝ) : ℂ)) *
        ((h⁻¹^n*secant θ^(n+1)) • test G (upVec n) (slopePair h θ p)) := by
  by_cases hc : cos θ = 0
  · have he : generator G κ h m θ = fun _ => 0 := by funext; simp [generator,hc]
    rw [he]
    simp [secant,hc]
  induction n generalizing p with
  | zero =>
    simp only [generator,if_neg hc,iteratedDeriv_zero,test,iteratedFDeriv_zero_apply,
      pow_zero,one_mul,zero_add,pow_one,secant,Complex.real_smul,Complex.ofReal_inv,
      Complex.ofReal_div]
    ring
  | succ n ih =>
    have hv : (Fin.cons up (upVec n) : Fin (n+1) → Plane) = upVec (n+1) := by
      funext i
      cases i using Fin.cases <;> simp [upVec]
    have he := ((along_test hG hn (p_path h θ p) (upVec n)).const_smul
      (h⁻¹^n*secant θ^(n+1))).const_mul (Complex.I * ((κ*h^m:ℝ) : ℂ))
    simp only [Pi.smul_apply] at he
    rw [iteratedDeriv_succ,funext (ih (by omega)),he.deriv,hv,smul_smul]
    congr 2
    rw [pow_succ (h⁻¹),pow_succ (secant θ) (n+1)]
    ring

#print axioms secant_hasDerivAt
#print axioms tan_hasDerivAt
#print axioms p_path
#print axioms graph_formula
#print axioms graph_path
#print axioms p_jet
end Helmholtz.P1S5Cone
end
