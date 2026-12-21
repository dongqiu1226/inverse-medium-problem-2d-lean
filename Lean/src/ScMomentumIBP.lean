import ScKernelMoments

/-!
Lemma 4.2, lines 822–828. Coordinate calculus for
the left kernel. The i/h factor is in physical units.
In particular there is no residual 2π after momentum
integration by parts.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


abbrev Coord := Fin 2
def axis (i : Coord) := EuclideanSpace.basisFun (Fin 2) ℝ i
def component (p : Plane) (i : Coord) := inner ℝ p (axis i)
def coefficientSlope (u : Plane → ℝ) (x : Plane) (i : Coord) :=
  fderiv ℝ u x (axis i)
def symStep (a : Phase → ℝ) (v : Phase) (z : Phase) := fderiv ℝ a z v
def dxSym (a : Phase → ℝ) (i : Coord) := symStep a (axis i,0)
def dpSym (a : Phase → ℝ) (i : Coord) := symStep a (0,axis i)
def momentumSym (a : Phase → ℝ) (i : Coord) (z : Phase) := component z.2 i*a z
def lapSym (a : Phase → ℝ) (z : Phase) := ‖z.2‖^2*a z

structure Regular (a : Phase → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ a
  compact : HasCompactSupport a

variable {a : Phase → ℝ} {h : ℝ}

theorem unit_axis (i : Coord) : ‖axis i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 i

theorem sum_components (p : Plane) :
    ∑ i : Coord, component p i • axis i = p := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have he (i : Coord) : component p i = b.repr p i := by
    rw [OrthonormalBasis.repr_apply_apply,component,real_inner_comm]
    rfl
  simp_rw [he]
  exact b.sum_repr p

theorem slope_pair (u : Plane → ℝ) (x z : Plane) :
    (∑ i : Coord, coefficientSlope u x i * component z i) = fderiv ℝ u x z := by
  have he := congrArg (fderiv ℝ u x) (sum_components z)
  rw [map_sum] at he
  simpa only [map_smul,smul_eq_mul,coefficientSlope,mul_comm] using he

theorem regular_step (ha : Regular a) (v : Phase) : Regular (symStep a v) := by
  have hs : ContDiff ℝ ∞ (fderiv ℝ a) := ha.smooth.fderiv_right (by simp)
  have hc : HasCompactSupport (fderiv ℝ a) := ha.compact.fderiv ℝ
  refine ⟨hs.clm_apply contDiff_const,
    (show IsCompact (tsupport (fderiv ℝ a)) from hc).of_isClosed_subset
      isClosed_closure (closure_mono ?_)⟩
  intro z hz he
  exact hz (by rw [symStep,show fderiv ℝ a z = 0 from he]; rfl)

theorem regular_product (ha : Regular a) {b : Phase → ℝ} (hb : ContDiff ℝ ∞ b) :
    Regular (fun z ↦ b z*a z) := by
  refine ⟨hb.mul ha.smooth,(show IsCompact (tsupport a) from ha.compact).of_isClosed_subset
    isClosed_closure (closure_mono ?_)⟩
  intro z hz he
  exact hz (by dsimp only; rw [show a z = 0 from he,mul_zero])

theorem regular_lap (ha : Regular a) : Regular (lapSym a) :=
  regular_product ha (b := fun z ↦ ‖z.2‖^2) (contDiff_snd.norm_sq ℝ)

theorem regular_momentum (ha : Regular a) (i : Coord) : Regular (momentumSym a i) := by
  apply regular_product ha (b := fun z ↦ component z.2 i)
  exact contDiff_snd.inner ℝ contDiff_const

theorem momentum_diff_complex (ha : Regular a) (i : Coord) :
    complexPhaseSymbol (dpSym a i) = symbolDiff (complexPhaseSymbol a) (axis i) := by
  funext z
  have he := Complex.ofRealCLM.hasFDerivAt.comp z
    ((ha.smooth.differentiable (by simp)) z).hasFDerivAt
  unfold symbolDiff
  change _ = fderiv ℝ (Complex.ofRealCLM ∘ a) z ((0:Plane),axis i)
  rw [he.fderiv]
  rfl

theorem kernel_ibp (ha : Regular a) (hh : 0 < h) (i : Coord) (x y : Plane) :
    leftPhase h (dpSym a i) x y =
      -(Complex.I / (h:ℂ)) * (component (x-y) i:ℂ) * leftPhase h a x y := by
  obtain ⟨hc,hk⟩ := complex_symbol_data ha.smooth ha.compact
  have he : phaseRate (diagonalScale (phaseScale h) x y) (axis i) =
      (Complex.I / (h:ℂ)) * (component (x-y) i:ℂ) := by
    unfold phaseRate component diagonalScale phaseScale
    rw [real_inner_smul_left]
    push_cast
    field_simp [hh.ne',Real.pi_ne_zero] <;> ring
  unfold leftPhase
  rw [momentum_diff_complex ha,symbol_diff_row hc,
    inverse_direction (row_symbol_smooth hc _) (row_symbol_compact hk _),he]
  ring

#print axioms unit_axis
#print axioms sum_components
#print axioms slope_pair
#print axioms regular_step
#print axioms regular_product
#print axioms regular_lap
#print axioms regular_momentum
#print axioms momentum_diff_complex
#print axioms kernel_ibp

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
