import ScKernelDiff

/-!
Lemma 4.2, lines 823–829. Exact decomposition into
the transport kernel and terms involving only the value
or first-order Taylor error of the coefficient.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def leadingKernel (h : ℝ) (u : Plane → ℝ) (a : Phase → ℝ) (x y : Plane) :=
  ∑ i : Coord, (2*(u x:ℂ)*leftPhase h (momentumSym (dxSym a i) i) x y -
    (coefficientSlope u x i:ℂ)*leftPhase h (lapSym (dpSym a i)) x y)

def taylorValue (u : Plane → ℝ) (x y : Plane) :=
  u x-u y-fderiv ℝ u x (x-y)

def correctionAt (h : ℝ) (u : Plane → ℝ) (a : Phase → ℝ) (x y : Plane) (i : Coord) :=
  ((coefficientSlope u y i - coefficientSlope u x i : ℝ):ℂ) *
    leftPhase h (momentumSym a i) x y -
  (Complex.I*(h:ℂ)) * ((u x:ℂ)*leftPhase h (dxSym (dxSym a i) i) x y +
    (coefficientSlope u x i:ℂ)*leftPhase h (dxSym a i) x y)

def correctionKernel (h : ℝ) (u w : Plane → ℝ) (a : Phase → ℝ) (x y : Plane) :=
  (Complex.I/(h:ℂ)) * (taylorValue u x y:ℂ) * leftPhase h (lapSym a) x y +
  (∑ i : Coord, correctionAt h u a x y i) -
  (Complex.I*(h:ℂ)) * ((w x-w y:ℝ):ℂ) * leftPhase h a x y

variable {a : Phase → ℝ} {h : ℝ}

theorem rate_cancel (hh : 0 < h) :
    -(Complex.I*(h:ℂ)) * (Complex.I/(h:ℂ)) = 1 := by
  have he : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  calc
    _ = -(Complex.I*Complex.I) := by field_simp [he] <;> ring
    _ = 1 := by rw [Complex.I_mul_I,neg_neg]

theorem rate_collect (p q U V K R S T : ℂ) (hp : q*p = 1) :
    q*(U*(p^2*K + 2*p*R) - V*(p^2*K) + p*S + T) =
      p*(U-V)*K + 2*U*R + S + q*T := by
  linear_combination (p*(U-V)*K+2*U*R+S)*hp

theorem divergence_split (hh : 0 < h) (ha : Regular a) (u w : Plane → ℝ) (x y : Plane) :
    commKernel h u w a x y =
      (Complex.I/(h:ℂ)) * ((u x-u y:ℝ):ℂ) * leftPhase h (lapSym a) x y +
      (∑ i : Coord, (2*(u x:ℂ)*leftPhase h (momentumSym (dxSym a i) i) x y +
        ((coefficientSlope u x i + coefficientSlope u y i:ℝ):ℂ) *
          leftPhase h (momentumSym a i) x y -
        (Complex.I*(h:ℂ)) * ((u x:ℂ)*leftPhase h (dxSym (dxSym a i) i) x y +
          (coefficientSlope u x i:ℂ)*leftPhase h (dxSym a i) x y))) -
      (Complex.I*(h:ℂ)) * ((w x-w y:ℝ):ℂ) * leftPhase h a x y := by
  let K := leftPhase h (lapSym a) x y
  let R := ∑ i : Coord, leftPhase h (momentumSym (dxSym a i) i) x y
  let S := ∑ i : Coord, ((coefficientSlope u x i + coefficientSlope u y i : ℝ):ℂ) *
    leftPhase h (momentumSym a i) x y
  let T := (∑ i : Coord, ((u x:ℂ)*leftPhase h (dxSym (dxSym a i) i) x y +
    (coefficientSlope u x i:ℂ)*leftPhase h (dxSym a i) x y)) +
    ((w x-w y:ℝ):ℂ)*leftPhase h a x y
  have h₀ : (Complex.I/(h:ℂ))*(-((h:ℂ)^2)) = -(Complex.I*(h:ℂ)) := by
    field_simp [Complex.ofReal_ne_zero.mpr hh.ne'] <;> ring
  have he := rate_collect _ _ (u x) (u y) K R S T (rate_cancel hh)
  unfold commKernel leftDivergence rightDivergence
  rw [← mul_sub,← mul_assoc,h₀,kinetic_output hh ha,kinetic_input hh ha]
  simp_rw [outgoing_derivative hh ha,incoming_derivative hh ha]
  simp only [K,R,S,T,Fin.sum_univ_two,Complex.ofReal_add,Complex.ofReal_sub] at he ⊢
  linear_combination he

theorem commutator_expansion (hh : 0 < h) (ha : Regular a)
    (u w : Plane → ℝ) (x y : Plane) :
    commKernel h u w a x y - leadingKernel h u a x y = correctionKernel h u w a x y := by
  rw [divergence_split hh ha]
  unfold leadingKernel correctionKernel correctionAt taylorValue
  rw [← slope_pair u x (x-y)]
  simp only [Fin.sum_univ_two,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub]
  linear_combination
    (coefficientSlope u x 0:ℂ) * kinetic_identity ha 0 hh x y +
    (coefficientSlope u x 1:ℂ) * kinetic_identity ha 1 hh x y

#print axioms rate_cancel
#print axioms rate_collect
#print axioms divergence_split
#print axioms commutator_expansion

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
