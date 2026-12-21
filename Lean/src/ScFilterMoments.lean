import ScCentralDefect

/-!
Paper line 1143. A real even Schwartz response and its
second absolute moment, in the convention exp(2π i x·ξ).
SchwartzResponse is the ordinary Schwartz inversion input.
All estimates on the actual perturbation are derived here.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def secondMass (b : Plane → ℝ) := ∫ z : Plane, |b z| * ‖z‖^2

structure EvenResponse (β b : Plane → ℝ) : Prop where
  inverse : ∀ z, (b z:ℂ) = planeProfile (fun ξ ↦ (β ξ:ℂ)) z
  parity : ∀ z, b (-z) = b z
  mass : (∫ z, b z) = 1
  finite : Integrable b
  second : Integrable (fun z ↦ |b z| * ‖z‖^2)

/-- B candidate. Schwartz inversion on real even compactly supported tests.
The normalization β(0)=1 is the mass condition. -/
def SchwartzResponse : Prop :=
  ∀ β : Plane → ℝ, ContDiff ℝ ∞ β → HasCompactSupport β →
    (∀ ξ, β (-ξ) = β ξ) → β 0 = 1 → ∃ b, EvenResponse β b

def exactLow (b q : Plane → ℝ) (h : ℝ) (x : Plane) :=
  ∫ z : Plane, b z * central q x (h • z)

variable {β b q θ : Plane → ℝ} {D h ε : ℝ}

theorem response_kernel (api : SchwartzResponse) (he : 0 < ε)
    (hb : flatCut β ε) : ∃ b, EvenResponse β b :=
  api β hb.1 (plateau_compact (a := ε) (b := 2*ε) hb)
    hb.2.2.1 (hb.2.2.2.1 0 (by simpa using he.le))

theorem mass_nonnegative (b : Plane → ℝ) : 0 ≤ secondMass b :=
  integral_nonneg (fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))

theorem low_error (hb : EvenResponse β b)
    (hc : Continuous q) (hD : 0 ≤ D)
    (h : ∀ x z, |central q x z - q x| ≤ D*‖z‖^2)
    (r : ℝ) (x : Plane) :
    |exactLow b q r x - q x| ≤ D*secondMass b*r^2 := by
  let g := fun z ↦ b z * (central q x (r • z) - q x)
  have h₁ : Continuous (fun z ↦ central q x (r • z) - q x) := by
    unfold central
    fun_prop
  have hm : AEStronglyMeasurable g volume :=
    hb.finite.aestronglyMeasurable.mul h₁.aestronglyMeasurable
  have hu (z : Plane) : ‖g z‖ ≤ D*r^2*(|b z| * ‖z‖^2) := by
    rw [Real.norm_eq_abs]
    unfold g
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (h x (r • z)) (abs_nonneg _)).trans_eq ?_
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have hi := hb.second.const_mul (D*r^2)
  have hg := hi.mono' hm (Eventually.of_forall hu)
  have ht : (fun z ↦ b z * central q x (r • z)) = fun z ↦ g z + b z*q x := by
    funext z
    unfold g
    ring
  rw [exactLow,ht,integral_add hg (hb.finite.mul_const _),
    integral_mul_const,hb.mass,one_mul,add_sub_cancel_right,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm g).trans ((integral_mono hg.norm hi hu).trans_eq ?_)
  rw [integral_const_mul,secondMass]
  ring

theorem cut_low_error (hb : EvenResponse β b)
    (hc : Continuous q) (hD : 0 ≤ D)
    (h : ∀ x z, |central q x z - q x| ≤ D*‖z‖^2)
    (ht : ∀ x, |θ x| ≤ 1) (hone : ∀ x, q x ≠ 0 → θ x = 1)
    (r : ℝ) (x : Plane) :
    |q x - θ x*exactLow b q r x| ≤ D*secondMass b*r^2 := by
  have hfix : θ x * q x = q x := by
    by_cases hh : q x = 0
    · simp [hh]
    rw [hone x hh,one_mul]
  rw [abs_sub_comm,← hfix,← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ht x)).trans
    (low_error hb hc hD h r x)

#print axioms response_kernel
#print axioms mass_nonnegative
#print axioms low_error
#print axioms cut_low_error

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
