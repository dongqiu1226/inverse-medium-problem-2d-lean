import Helmholtz.P1AngularJets
import Helmholtz.P1Arc

/-! TeX 2285–2311 and 2483. Reversal is in the observation angle
alone. The two cone terms are controlled directly in HS norm. A
uniform bound on the remaining scalar integrals suffices, with no
regularity premise on those integrals beyond the displayed identity. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real
namespace Helmholtz.Instability.P1HS.Cone.WFC1
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ (Waves arc))

def opposite (A : Kernel Angle) : Kernel Angle :=
  ⟨fun x => A (x + az π), A.continuous.comp (continuous_id.add continuous_const)⟩

theorem opposite_norm (A : Kernel Angle) :
    ‖kernelMap arc basis (opposite A)‖ = ‖kernelMap arc basis A‖ := by
  have he : ‖columns arc basis (opposite A)‖^2 = ‖columns arc basis A‖^2 := by
    rw [kernel_energy,kernel_energy]
    exact integral_add_right_eq_self (fun x => ∫ y, ‖A x y‖^2 ∂arc) (az π)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem split_norm (A P Q : Kernel Angle) (c : ℝ) {ε : ℝ}
    (hc : 0 ≤ c) (he : 0 ≤ ε)
    (h : ∀ x y, ‖A x y - c • (P (x + az π) y + Q (x + az π) y)‖ ≤ c*ε) :
    ‖kernelMap arc basis A‖ ≤ c * (‖kernelMap arc basis P‖ +
      ‖kernelMap arc basis Q‖ + 2*π*ε) := by
  let V := A - c • (opposite P + opposite Q)
  have hv : ‖V‖ ≤ c*ε := by
    refine (ContinuousMap.norm_le _ (mul_nonneg hc he)).mpr (fun x => ?_)
    exact (ContinuousMap.norm_le _ (mul_nonneg hc he)).mpr (h x)
  have hb : ‖kernelMap arc basis V‖ ≤ 2*π * (c*ε) := by
    have hh := kernel_bound arc basis V
    rw [arc_mass] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  have ha : A = c • (opposite P + opposite Q) + V := by unfold V; abel
  rw [ha,map_add,map_smul,map_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hc]
  refine (add_le_add (mul_le_mul_of_nonneg_left (norm_add_le _ _) hc) hb).trans_eq ?_
  rw [opposite_norm,opposite_norm]
  ring

theorem split_jet {n : ℕ} {F : ℝ → Kernel Angle}
    {S : ℝ → Waves arc →L[ℂ] Waves arc} (hf : ContDiffAt ℝ (n+1 : ℕ) F 0)
    (hs : ∀ t, includeHS basis (kernelMap arc basis (F t)) = S t - 1)
    (P Q : Kernel Angle) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ x y, ‖iteratedDeriv (n+1) (fun t => F t x y) 0 -
      ((n+1).factorial : ℝ) • (P (x + az π) y + Q (x + az π) y)‖ ≤
      ((n+1).factorial : ℝ)*ε) :
    ∃ v : Columns ι (Waves arc), includeHS basis v = iteratedDeriv (n+1) S 0 ∧
      ‖v‖ ≤ ((n+1).factorial : ℝ) *
        (‖kernelMap arc basis P‖ + ‖kernelMap arc basis Q‖ + 2*π*ε) := by
  refine ⟨kernelMap arc basis (iteratedDeriv (n+1) F 0),?_,
    split_norm basis _ P Q _ (by positivity) he ?_⟩
  · let L := (includeHS basis).comp (kernelMap arc basis)
    have hS : S = fun t => 1 + L (F t) := by
      funext t
      change S t = 1 + includeHS basis (kernelMap arc basis (F t))
      rw [hs,add_comm,sub_add_cancel]
    rw [hS,iteratedDeriv_const_add (Nat.succ_pos _)]
    exact (differentiate L hf).symm
  · intro x y
    let ev : Kernel Angle →L[ℝ] ℂ :=
      (ContinuousMap.evalCLM ℝ y).comp (ContinuousMap.evalCLM ℝ x)
    have hh := h x y
    have e : iteratedDeriv (n+1) (fun t => F t x y) 0 =
        iteratedDeriv (n+1) F 0 x y := differentiate ev hf
    rw [e] at hh
    exact hh

#print axioms opposite_norm
#print axioms split_norm
#print axioms split_jet
end Helmholtz.Instability.P1HS.Cone.WFC1


