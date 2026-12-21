import ScLongLeak

/-!
Lemma 4.8, lines 1234–1245. The second-order loss
is sufficient for an arbitrary target M after integration
in time. There is no output operator estimate in the inputs.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def pairAlternatives (h r R A C : ℝ) (u v : Plane → ℂ) : Prop :=
  (rowSize u A ∧ rowCap v C) ∨ (rowCap u C ∧ rowSize v A) ∨
    ∃ p q : Plane → ℂ, Integrable p ∧ Integrable q ∧ sumSupported h r R p q ∧
      MemLp (incomingRow p) 2 volume ∧
      rowSize (fun y ↦ u y - incomingRow p y) A ∧
      rowSize (fun y ↦ v y - incomingRow q y) A ∧ rowCap v C ∧ rowCap (incomingRow p) C

variable {W V : Kernel} {S : Set Plane} {a : ℝ → ℝ}
variable {h r R T A D C M : ℝ} {P : ℝ → Op} {T₁ : Op}
variable {φ : Plane → ℝ} {u v : Plane → ℂ}

theorem box_leak (inv : SmoothInversion) (hi : InverseL1 physicalFrame)
    (hh : 0 < h) (hr : 0 < r) (hφ : SumAnnulus r R φ)
    (hP : Acts physicalFrame P (complexSymbol φ)) (hn : ‖P h‖ ≤ 1)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hb : pairAlternatives h r R A C u v) (f : Signal) :
    ‖∫ y : Plane, u y*v y*(f-P h f : Signal) y‖ ≤ 4*(A*C)*‖f‖ := by
  have hl : 2*(A*C)*‖f‖ ≤ 4*(A*C)*‖f‖ := by gcongr; norm_num
  rcases hb with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨p,q,hp,hq,hs,hm,h₁,h₂,h₃,h₄⟩
  · exact (missed_leak h₁ h₂ ha hn f).trans hl
  · simp_rw [mul_comm (u _) (v _)]
    exact (missed_leak h₂ h₁ ha hn f).trans hl
  exact (retained_leak inv hi hh hr hφ hP hn hp hq hs hm h₁ h₂ ha ha h₃ h₄ f).trans_eq
    (by ring)

theorem annulus_rapid (inv : SmoothInversion) (hi : InverseL1 physicalFrame)
    (hh : 0 < h) (hr : 0 < r) (hφ : SumAnnulus r R φ)
    (hP : Acts physicalFrame P (complexSymbol φ)) (hn : ‖P h‖ ≤ 1)
    (hA : 0 ≤ A) (hc : 0 ≤ C) (hD : 0 ≤ D)
    (ha : Continuous a) (hw : joint W) (hv : joint V)
    (hs : IsCompact S) (hS : ∀ t, supportedPair S (W t))
    (hd : ∀ t ∈ Icc (-T) T, |a t| ≤ D)
    (ht : kernelAction T₁ (piece h T a W V))
    (hb : ∀ x : Plane, ∀ t ∈ Icc (-T) T, a t ≠ 0 →
      pairAlternatives h r R (A*h^(M+2)) (C*(h⁻¹)^3) (W t x) (V (-t) x)) :
    ‖T₁ - T₁.comp (P h)‖ ≤ 4*timeFactor S T D*A*C*h^M := by
  have h₁ : 0 ≤ A*h^(M+2) := by positivity
  have h₂ : 0 ≤ C*(h⁻¹)^3 := by positivity
  have ht' := annular_time_error (P := P h) hh hD
    (show 0 ≤ 4*(A*h^(M+2)*(C*(h⁻¹)^3)) by positivity)
    ha hw hv hs hS hd ht
    (fun x t hu he f ↦ box_leak inv hi hh hr hφ hP hn h₁ h₂ (hb x t hu he) f)
  refine ht'.trans_eq ?_
  rw [Real.rpow_add hh,Real.rpow_ofNat]
  field_simp [hh.ne'] <;> ring

#print axioms box_leak
#print axioms annulus_rapid

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
