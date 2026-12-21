import ScPhaseShift

/-!
Lemma 4.2, line 827. At the output endpoint there
is an additional position derivative which is absent
from the source derivative. The squared frequency term
is the same for both endpoints.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


variable {a : Phase → ℝ} {h : ℝ}

theorem outgoing_rate (hh : 0 < h) (ha : Regular a) (x y : Plane) (i : Coord) :
    HasDerivAt (fun t : ℝ ↦ leftPhase h a (x+t • axis i) y)
      ((Complex.I/(h:ℂ))*leftPhase h (momentumSym a i) x y + leftPhase h (dxSym a i) x y) 0 := by
  have hd : Regular (dxSym a i) := regular_step ha _
  let F := fun (t : ℝ) (p : Plane) ↦
    phaseIn h (axisShift x i t) y p * (a (axisShift x i t,p):ℂ)
  let c := Complex.I/(h:ℂ)
  let G := fun (t : ℝ) (p : Plane) ↦ c * (phaseIn h (axisShift x i t) y p *
    (momentumSym a i (axisShift x i t,p):ℂ)) +
    phaseIn h (axisShift x i t) y p * (dxSym a i (axisShift x i t,p):ℂ)
  have he (p : Plane) (t : ℝ) : HasDerivAt (fun s ↦ F s p) (G t p) t := by
    have h₁ := (phase_shift hh x y p i t).1.mul (phase_shift_symbol ha x p i t)
    convert! h₁ using 1 <;> try rfl
    unfold G c waveNumber momentumSym
    push_cast
    ring
  have hi (t : ℝ) : Integrable (F t) := left_integrand ha h _ _
  have hg (t : ℝ) : Integrable (G t) :=
    ((left_integrand (regular_momentum ha i) h _ _).const_mul c).add
      (left_integrand hd h _ _)
  obtain ⟨b,hb,hu⟩ := regular_envelope (regular_momentum ha i)
  obtain ⟨e,he',hv⟩ := regular_envelope hd
  have bound (p : Plane) (t : ℝ) (_ : t ∈ (univ : Set ℝ)) :
      ‖G t p‖ ≤ ‖c‖*b p + e p := by
    unfold G
    refine (norm_add_le _ _).trans ?_
    simp only [phaseIn,norm_mul,phase_norm,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu _ p) (norm_nonneg _)) (hv _ p)
  obtain ⟨_,hj⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (univ_mem : (univ : Set ℝ) ∈ 𝓝 (0:ℝ))
    (Eventually.of_forall fun t ↦ (hi t).aestronglyMeasurable) (hi 0)
    (hg 0).aestronglyMeasurable (Eventually.of_forall bound) ((hb.const_mul ‖c‖).add he')
    (Eventually.of_forall fun p t _ ↦ he p t)
  have ht := (hj.const_mul ((((phaseScale h)^2:ℝ):ℂ)⁻¹))
  simp only [F,G,c,phaseIn,axisShift,zero_smul,add_zero] at ht
  rw [integral_add ((left_integrand (regular_momentum ha i) h x y).const_mul _)
    (left_integrand hd h x y),integral_const_mul] at ht
  unfold leftPhase inverseIntegral symbolRow complexPhaseSymbol
  convert! ht using 1 <;> try rfl
  ring

theorem outgoing_derivative (hh : 0 < h) (ha : Regular a) (x y : Plane) (i : Coord) :
    positionSlope (leftPhase h a) i x y =
      (Complex.I/(h:ℂ))*leftPhase h (momentumSym a i) x y + leftPhase h (dxSym a i) x y :=
  (outgoing_rate hh ha x y i).deriv

theorem symbol_product_x (ha : Regular a) (i j : Coord) :
    dxSym (momentumSym a i) j = momentumSym (dxSym a j) i := by
  funext z
  have hd : HasDerivAt (axisShift z.1 j) (axis j) 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (axis j)).const_add z.1
  have hp := hd.prodMk (hasDerivAt_const (0:ℝ) z.2)
  have h₁ := ((ha.smooth.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt (0:ℝ) hp
  have h₂ := (((regular_momentum ha i).smooth.differentiable (by simp)) _).hasFDerivAt
    |>.comp_hasDerivAt (0:ℝ) hp
  have he := h₂.unique (h₁.const_mul (component z.2 i))
  simpa only [axisShift,zero_smul,add_zero,Prod.mk.eta,dxSym,symStep,momentumSym] using he

theorem kinetic_components (p : Plane) :
    ‖p‖^2 = component p 0 * component p 0 + component p 1 * component p 1 := by
  have he := congrArg (fun z ↦ inner ℝ p z) (sum_components p)
  simp only [Fin.sum_univ_two,inner_add_right,real_inner_smul_right,component,
    real_inner_self_eq_norm_sq] at he
  exact he.symm

theorem kinetic_sum (ha : Regular a) (h : ℝ) (x y : Plane) :
    leftPhase h (lapSym a) x y =
      leftPhase h (momentumSym (momentumSym a 0) 0) x y +
      leftPhase h (momentumSym (momentumSym a 1) 1) x y := by
  have hk (i : Coord) := regular_momentum (regular_momentum ha i) i
  have he : ∀ p : Plane, lapSym a (x,p) =
      1*momentumSym (momentumSym a 0) 0 (x,p) + 1*momentumSym (momentumSym a 1) 1 (x,p) := by
    intro p
    simp only [lapSym,momentumSym,kinetic_components]
    ring
  simpa using phase_linear (hk 0) (hk 1) h x y 1 1 he

#print axioms outgoing_rate
#print axioms outgoing_derivative
#print axioms symbol_product_x
#print axioms kinetic_components
#print axioms kinetic_sum

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
