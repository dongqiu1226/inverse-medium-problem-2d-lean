import Helmholtz.P1S6WignerSupport
import Helmholtz.P1S6WignerTrim

/-! Lemma 6.3, lines 2513–2555. Class C. Weyl quantization tested against Schwartz functions. The standard distributional pairing is needed only for real order minus two symbols. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
variable {t : ℝ} {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ}

open TestSpace
abbrev DiskOp := Waves area →L[ℂ] Waves area

def WignerIdentity (A : Op ℂ DiskOp) :=
  ∀ t : ℝ, 0 < t → ∀ a : Slice ℂ, SymbolSequence orderMinusTwo (fun _ => a) →
    ∀ f g : CompactTest,
      inner ℂ (insertTest f) (realOp A t a (insertTest g)) =
        (((2*π*t:ℝ)^2)⁻¹:ℝ) • ∫ z, ∫ ξ, (a (z,ξ):ℂ) * wigner f g z t ξ

variable {A : Op ℂ DiskOp} {a : Slice ℂ}

theorem wigner_symmetry (hw : WignerIdentity A) (ht : 0 < t)
    (ha : SymbolSequence orderMinusTwo (fun _ => a)) :
    (realOp A t a)† = realOp A t a := by
  apply ContinuousLinearMap.ext
  refine congrFun (test_dense.equalizer ((realOp A t a)†).continuous (realOp A t a).continuous ?_)
  funext g
  apply test_eq test_dense
  intro f
  simp only [Function.comp_apply]
  rw [adjoint_inner_right,← inner_conj_symm,hw t ht a ha,hw t ht a ha,
    Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal,← integral_conj]
  simp_rw [← integral_conj,map_mul,Complex.conj_ofReal,wigner_conj]

theorem wigner_local (hw : WignerIdentity A) (hk : Realizes volume (density χ) K)
    (ht : 0 < t) (hr : 2*π*χ.rOut ≤ 1/32) (ha : Spatial a) (g : CompactTest) :
    trimOp (realOp A t (K t a) (insertTest g)) = realOp A t (K t a) (insertTest g) := by
  apply trim_fix
  intro f
  rw [hw t ht _ (masked_decay hk ht ha)]
  simp only [masked_pair_zero hk ht hr ha (exteriorTest f) g (exterior_zero f),
    integral_zero,smul_zero]

#print axioms WignerIdentity
#print axioms wigner_symmetry
#print axioms wigner_local
end Helmholtz.Instability.P1HS

