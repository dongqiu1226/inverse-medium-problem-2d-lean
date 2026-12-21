import Helmholtz.P1S6BumpMask
import Helmholtz.P1S6CutTransfer

/-! Lemma 6.3, lines 2513–2555. Class C. The mask is identically the identity on all momentum-independent multiplication symbols, including the actual ripple. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
open Complex

open Cutoff MeasureTheory
variable [MeasurableSpace E] [BorelSpace E] {K : Mask E} {χ : ContDiffBump (0:E)}

theorem mask_position {φ : E → ℝ} (hφ : Density volume φ) (hk : Realizes volume φ K)
    {f : E → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (t : ℝ) :
    K t (fun z => f z.1) = fun z => f z.1 := by
  obtain ⟨y,h⟩ := hf.norm.exists_forall_ge_of_hasCompactSupport hc.norm
  rw [hk t (fun z => f z.1) (hf.comp continuous_fst) ⟨‖f y‖,fun z => h z.1⟩]
  funext z
  simp [avg,shift,smul_eq_mul,integral_mul_const,hφ.unit]

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem signal_cut {φ : E → ℝ} (hφ : Density volume φ) (hk : Realizes volume φ K)
    (A : Op E F) (x : Regime) : M.signal (cutOp K A) x = M.signal A x := by
  change A x.h (extendMask K x.h (toComplex (fun z => M.Q x.N z.1))) = _
  rw [extend_real,mask_position hφ hk (M.sq _).continuous (M.cq _)]
  rfl

theorem mask_rapid_cutoff (hk : Realizes volume (density χ) K) : Rapid K := by
  let σ : ContDiffBump (0:E) := ⟨χ.rIn/2,χ.rIn,half_pos χ.rIn_pos,half_lt_self χ.rIn_pos⟩
  exact rapid_of_nested (density_ok χ) (density_ok σ) (density_nested χ σ le_rfl) hk

#print axioms mask_rapid_cutoff
#print axioms mask_position
#print axioms signal_cut
end Model
end Helmholtz.Instability.P1Flow

