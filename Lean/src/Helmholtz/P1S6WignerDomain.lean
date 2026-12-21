import Helmholtz.P1S6WignerKinetic
import Helmholtz.P1S6Medium

/-! Lemma 6.3, lines 2513–2555. Class C. The restricted differential expression is now the actual physical potential from the oscillatory model. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
variable {t : ℝ} {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ}

open TestSpace
variable {A : Op ℂ DiskOp} {P D : CompOp ℂ DiskOp} {a : Slice ℂ}

variable (M : Model ℂ) (x : Regime)

theorem principal_identity :
    input M.p 0 x = kineticSymbol -
      ((fun p : ℂ × ℂ => M.r p.1) + x.b • (fun p : ℂ × ℂ => M.Q x.N p.1)) := by
  funext y
  change ‖y.2‖^2 - (1 + M.r y.1 + x.b * M.Q x.N y.1) =
    ‖y.2‖^2 - 1 - (M.r y.1 + x.b * M.Q x.N y.1)
  ring

theorem masked_differential (hw : WeylDefinitions A P D) (hk : Realizes volume (density χ) K)
    (hr : 2*π*χ.rOut ≤ 1/32) (ha : Spatial a) :
    LeftOn insertTest (freeDifferential x.h)
      (baseOp area coordinates M + x.b • waveOp area coordinates M x.N)
      (realOp A x.h (K x.h a)) (P x.h (input M.p 0 x) (K x.h a)) := by
  intro f
  obtain ⟨k,he,hf⟩ := kinetic_local hw hk x.hp hr ha f
  refine ⟨k,he,?_⟩
  have hm := hw.multiplier x.h x.hp _ (masked_decay hk x.hp ha) M.r M.sr M.cr
  have hq := hw.multiplier x.h x.hp _ (masked_decay hk x.hp ha) (M.Q x.N) (M.sq x.N) (M.cq x.N)
  rw [principal_identity,map_sub,map_add,map_smul]
  simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
    hm,hq,sub_apply,add_apply,smul_apply,comp_apply,he,hf]
  rfl

theorem true_products (hw : WeylDefinitions A P D) (hk : Realizes volume (density χ) K)
    (hr : 2*π*χ.rOut ≤ 1/32) :
    OnTests insertTest (freeDifferential x.h)
      (baseOp area coordinates M + x.b • waveOp area coordinates M x.N)
      x.h (input M.p 0 x) (cutOp K A) (cutLeft K P) (cutRight K D) := by
  intro a ha
  rw [real_cut]
  have h := masked_differential M x hw hk hr ha
  refine ⟨h,?_⟩
  have hz := masked_decay hk x.hp ha
  exact Eq.mpr (congrArg₂ (LeftOn insertTest (freeDifferential x.h)
    (baseOp area coordinates M + x.b • waveOp area coordinates M x.N))
    (wigner_symmetry hw.phase x.hp hz)
    (hw.dual x.h x.hp _ _ hz (principal_sequence M x))) h

#print axioms principal_identity
#print axioms masked_differential
#print axioms true_products
end Helmholtz.Instability.P1HS

