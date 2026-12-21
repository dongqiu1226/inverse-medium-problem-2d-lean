import ScCommutatorSchur
import ScHamiltonMesh

/-!
Lemma 4.2, equation (823). The leading Fourier kernel
is exactly the left quantization of the Hamilton derivative
used in the limiting polygonal dynamics. This identification
is valid at arbitrary energies.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph


def bracketPart (u : Fn) (a : Phase → ℝ) (i : Coord) (z : Phase) :=
  2*u z.1 * momentumSym (dxSym a i) i z -
    coefficientSlope u z.1 i * lapSym (dpSym a i) z

def hamiltonAction (m : Fn) (a : Phase → ℝ) (z : Phase) :=
  fderiv ℝ a z (hamField m z)

variable {m u : Fn} {a : Phase → ℝ}

theorem pair_components (p : Phase) :
    (∑ i : Coord, (component p.1 i • (axis i,(0:Plane)) +
      component p.2 i • ((0:Plane),axis i))) = p := by
  have h₁ := sum_components p.1
  have h₂ := sum_components p.2
  rw [Fin.sum_univ_two] at h₁ h₂ ⊢
  apply Prod.ext
  · simpa using h₁
  · simpa using h₂

theorem differential_parts (a : Phase → ℝ) (z p : Phase) :
    fderiv ℝ a z p = ∑ i : Coord, (component p.1 i * dxSym a i z +
      component p.2 i * dpSym a i z) := by
  have he := congrArg (fderiv ℝ a z) (pair_components p)
  rw [map_sum] at he
  simpa only [map_add,map_smul,smul_eq_mul,dxSym,dpSym,symStep] using he.symm

theorem reciprocal_slope (hm : ContDiff ℝ ∞ m) (hp : ∀ x, 0 < m x)
    (x : Plane) (i : Coord) :
    coefficientSlope (principalCoeff m) x i = -coefficientSlope m x i / m x^2 := by
  have hu : ContDiff ℝ ∞ (principalCoeff m) :=
    contDiff_iff_contDiffAt.mpr (fun x ↦ hm.contDiffAt.inv (hp x).ne')
  have hd := axis_has_deriv hm x i
  have hn : m (x+(0:ℝ) • axis i) ≠ 0 := by simpa using (hp x).ne'
  have he := (axis_has_deriv hu x i).unique (hd.inv hn)
  simpa only [zero_smul,add_zero,firstAlong,neg_div] using he

theorem field_parts (hm : ContDiff ℝ ∞ m) (hp : ∀ x, 0 < m x)
    (z : Phase) (i : Coord) :
    component (hamField m z).1 i = 2*principalCoeff m z.1 * component z.2 i ∧
    component (hamField m z).2 i = -coefficientSlope (principalCoeff m) z.1 i*‖z.2‖^2 := by
  constructor
  · simp only [component,hamField,real_inner_smul_left,principalCoeff,div_eq_mul_inv]
  rw [reciprocal_slope hm hp]
  change inner ℝ (sampledEnergy m z • force m z.1) (axis i) = _
  rw [real_inner_comm,real_inner_smul_right,force_inner,sampledEnergy,coefficientSlope]
  field_simp [(hp z.1).ne'] <;> ring

theorem bracket_components (hm : ContDiff ℝ ∞ m) (hp : ∀ x, 0 < m x)
    (a : Phase → ℝ) (z : Phase) :
    hamiltonAction m a z = ∑ i : Coord, bracketPart (principalCoeff m) a i z := by
  rw [hamiltonAction,differential_parts]
  apply Finset.sum_congr rfl
  intro i _
  rw [(field_parts hm hp z i).1,(field_parts hm hp z i).2]
  unfold bracketPart momentumSym lapSym
  ring

theorem regular_bracket (hu : ContDiff ℝ ∞ u) (ha : Regular a) (i : Coord) :
    Regular (bracketPart u a i) := by
  have h₁ := regular_product (regular_momentum (show Regular (dxSym a i) from
    regular_step ha _) i) (b := fun z ↦ 2*u z.1) (contDiff_const.mul (hu.comp contDiff_fst))
  have hc : ContDiff ℝ ∞ (fun z : Phase ↦ coefficientSlope u z.1 i) :=
    (axial_step hu i).comp contDiff_fst
  have h₂ := regular_product (regular_lap (show Regular (dpSym a i) from
    regular_step ha _)) hc
  exact ⟨h₁.smooth.sub h₂.smooth,h₁.compact.sub h₂.compact⟩


theorem leading_identification (hm : ContDiff ℝ ∞ m) (hp : ∀ x, 0 < m x)
    (ha : Regular a) (h : ℝ) (x y : Plane) :
    leadingKernel h (principalCoeff m) a x y = leftPhase h (hamiltonAction m a) x y := by
  let u := principalCoeff m
  have hu : ContDiff ℝ ∞ u :=
    contDiff_iff_contDiffAt.mpr (fun x ↦ hm.contDiffAt.inv (hp x).ne')
  have he (i : Coord) : leftPhase h (bracketPart u a i) x y =
      2*(u x:ℂ)*leftPhase h (momentumSym (dxSym a i) i) x y -
      (coefficientSlope u x i:ℂ)*leftPhase h (lapSym (dpSym a i)) x y := by
    have h₁ := regular_momentum (show Regular (dxSym a i) from regular_step ha _) i
    have h₂ := regular_lap (show Regular (dpSym a i) from regular_step ha _)
    rw [phase_linear (g := bracketPart u a i) h₁ h₂ h x y (2*u x)
      (-coefficientSlope u x i) (by intro p; unfold bracketPart; ring)]
    push_cast
    ring
  have hs (p : Plane) : hamiltonAction m a (x,p) =
      1*bracketPart u a 0 (x,p) + 1*bracketPart u a 1 (x,p) := by
    rw [bracket_components hm hp,Fin.sum_univ_two,one_mul,one_mul]
  rw [phase_linear (regular_bracket hu ha 0) (regular_bracket hu ha 1) h x y 1 1 hs]
  simp only [leadingKernel,Fin.sum_univ_two,he,Complex.ofReal_one,one_mul,u]

#print axioms pair_components
#print axioms differential_parts
#print axioms reciprocal_slope
#print axioms field_parts
#print axioms bracket_components
#print axioms regular_bracket
#print axioms leading_identification

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
