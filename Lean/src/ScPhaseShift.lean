import ScKineticIdentity

/-!
Lemma 4.2, lines 822–828. The first derivatives of the
actual kernel are obtained by differentiating under the integral.
The curve moves just one endpoint.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def positionSlope (F : SpatialKernel) (i : Coord) (x y : Plane) :=
  deriv (fun t : ℝ ↦ F (x + t • axis i) y) 0

def sourceSlope (F : SpatialKernel) (i : Coord) (x y : Plane) :=
  deriv (fun t : ℝ ↦ F x (y + t • axis i)) 0

def axisShift (x : Plane) (i : Coord) (t : ℝ) := x+t • axis i

def waveNumber (h : ℝ) (p : Plane) (i : Coord) :=
  (Complex.I/(h:ℂ))*(component p i : ℂ)

def phaseIn (h : ℝ) (x y p : Plane) := posPhase (diagonalScale (phaseScale h) x y) p

variable {a : Phase → ℝ} {h : ℝ}

theorem phase_shift (hh : 0 < h) (x y p : Plane) (i : Coord) (t : ℝ) :
    HasDerivAt (fun s ↦ phaseIn h (axisShift x i s) y p)
        (phaseIn h (axisShift x i t) y p * waveNumber h p i) t ∧
    HasDerivAt (fun s ↦ phaseIn h x (axisShift y i s) p)
        (phaseIn h x (axisShift y i t) p * (-waveNumber h p i)) t := by
  have he (x y : Plane) :
      phaseIn h x y p = Complex.exp (((inner ℝ (x-y) p/h:ℝ):ℂ)*Complex.I) := by
    unfold phaseIn posPhase diagonalScale phaseScale
    rw [real_inner_smul_left]
    apply congrArg Complex.exp
    push_cast
    field_simp [Real.pi_ne_zero,hh.ne'] <;> ring
  have hd : HasDerivAt (fun t : ℝ ↦ (t:ℂ)) 1 t := by
    simpa using! Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)
  let z := ((inner ℝ (x-y) p/h:ℝ):ℂ)*Complex.I
  have h₁ (s : ℝ) :
      phaseIn h (axisShift x i s) y p = Complex.exp (z+(s:ℂ)*waveNumber h p i) := by
    rw [he,axisShift,add_sub_right_comm,inner_add_left,real_inner_smul_left,
      real_inner_comm p (axis i)]
    apply congrArg Complex.exp
    unfold z waveNumber component
    push_cast
    ring
  have h₂ (s : ℝ) :
      phaseIn h x (axisShift y i s) p = Complex.exp (z+(s:ℂ)*(-waveNumber h p i)) := by
    rw [he,axisShift,← sub_sub,inner_sub_left,real_inner_smul_left,
      real_inner_comm p (axis i)]
    apply congrArg Complex.exp
    unfold z waveNumber component
    push_cast
    ring
  simp_rw [h₁,h₂]
  exact ⟨by simpa using ((hd.mul_const (waveNumber h p i)).const_add z).cexp,
    by simpa using ((hd.mul_const (-waveNumber h p i)).const_add z).cexp⟩

theorem phase_shift_symbol (ha : Regular a) (x p : Plane) (i : Coord) (t : ℝ) :
    HasDerivAt (fun s ↦ (a (axisShift x i s,p):ℂ)) (dxSym a i (axisShift x i t,p):ℂ) t := by
  have he : HasDerivAt (axisShift x i) (axis i) t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (axis i)).const_add x
  have hf := he.prodMk (hasDerivAt_const t p)
  have hd := ((ha.smooth.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hf
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd

theorem regular_envelope (ha : Regular a) :
    ∃ b : Plane → ℝ, Integrable b ∧ ∀ x p, ‖(a (x,p):ℂ)‖ ≤ b p := by
  obtain ⟨hc,hk⟩ := complex_symbol_data ha.smooth ha.compact
  exact symbol_envelope hc.continuous hk

theorem incoming_rate (hh : 0 < h) (ha : Regular a) (x y : Plane) (i : Coord) :
    HasDerivAt (fun t : ℝ ↦ leftPhase h a x (y+t • axis i))
      (-(Complex.I/(h:ℂ))*leftPhase h (momentumSym a i) x y) 0 := by
  let F := fun (t : ℝ) (p : Plane) ↦ phaseIn h x (axisShift y i t) p * (a (x,p):ℂ)
  let c := -(Complex.I/(h:ℂ))
  let G := fun (t : ℝ) (p : Plane) ↦
    c * (phaseIn h x (axisShift y i t) p * (momentumSym a i (x,p):ℂ))
  have he (p : Plane) (t : ℝ) : HasDerivAt (fun s ↦ F s p) (G t p) t := by
    have hd := ((phase_shift hh x y p i t).2).mul_const (a (x,p):ℂ)
    convert! hd using 1 <;> try rfl
    unfold G c waveNumber momentumSym
    push_cast
    ring
  have hi (t : ℝ) : Integrable (F t) := left_integrand ha h _ _
  have hg (t : ℝ) : Integrable (G t) := (left_integrand (regular_momentum ha i) h _ _).const_mul c
  obtain ⟨b,hb,hu⟩ := regular_envelope (regular_momentum ha i)
  have bound (p : Plane) (t : ℝ) (_ : t ∈ (univ : Set ℝ)) : ‖G t p‖ ≤ ‖c‖*b p := by
    simp only [G,phaseIn,norm_mul,phase_norm,one_mul]
    exact mul_le_mul_of_nonneg_left (hu x p) (norm_nonneg _)
  obtain ⟨_,hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (univ_mem : (univ : Set ℝ) ∈ 𝓝 (0:ℝ))
    (Eventually.of_forall fun t ↦ (hi t).aestronglyMeasurable) (hi 0)
    (hg 0).aestronglyMeasurable (Eventually.of_forall bound) (hb.const_mul ‖c‖)
    (Eventually.of_forall fun p t _ ↦ he p t)
  have ht := (hd.const_mul ((((phaseScale h)^2:ℝ):ℂ)⁻¹))
  simp only [F,G,phaseIn,axisShift,zero_smul,add_zero,integral_const_mul] at ht
  unfold leftPhase inverseIntegral symbolRow complexPhaseSymbol
  simp only [c] at ht
  convert! ht using 1 <;> try rfl
  ring

theorem incoming_derivative (hh : 0 < h) (ha : Regular a) (x y : Plane) (i : Coord) :
    sourceSlope (leftPhase h a) i x y =
      -(Complex.I/(h:ℂ))*leftPhase h (momentumSym a i) x y :=
  (incoming_rate hh ha x y i).deriv

#print axioms phase_shift
#print axioms phase_shift_symbol
#print axioms regular_envelope
#print axioms incoming_rate
#print axioms incoming_derivative

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
