import Mathlib.MeasureTheory.Integral.Prod
import Helmholtz.P1S6Marginal

/-! Section 6. The horizontal transform and the transverse modal amplitudes commute. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def row (ξ : ℝ) (ψ : ℝ → ℂ) (w : ℝ × ℝ → ℂ) (y : ℝ) :=
  slice ξ ψ (fun x => w (x,y))

def modal (e : ℝ → ℝ) (w : ℝ × ℝ → ℂ) (x : ℝ) := moment (fun y => w (x,y)) e

variable {w : ℝ × ℝ → ℂ} {ψ : ℝ → ℂ} {e : ℝ → ℝ}

theorem Patch.weighted_deriv (hw : Patch w) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) :
    deriv (fun x => ∫ y, g y * w (x,y)) = fun x => ∫ y, g y * dx w (x,y) := by
  have ht : Patch (fun z => g z.2 * w z) := hw.weight (hg.comp contDiff_snd)
  refine ht.marginal_deriv.trans ?_
  funext x
  apply integral_congr_ae
  refine Eventually.of_forall (fun y => ?_)
  have hh := congrFun (ht.derivX y) x
  have hd := (((hw.lineX y).smooth.differentiable (by simp) x).hasDerivAt.const_mul (g y)).deriv
  rw [hw.derivX] at hd
  exact hh.symm.trans hd

theorem Patch.mirror_dx (hw : Patch w) :
    dx (fun z => w (z.2,z.1)) = fun z => dy w (z.2,z.1) := by
  funext z
  exact (congrFun (hw.mirror.derivX z.2) z.1).symm.trans
    (congrFun (hw.derivY z.2) z.1)

theorem Patch.row_test (hw : Patch w) (ξ : ℝ) (hψ : Test ψ) : Test (row ξ ψ w) :=
  (hw.mirror.weight ((kernel_test ξ hψ).smooth.comp contDiff_snd)).marginal_test

theorem Patch.row_deriv (hw : Patch w) (ξ : ℝ) (hψ : Test ψ) :
    deriv (row ξ ψ w) = row ξ ψ (dy w) := by
  refine (hw.mirror.weighted_deriv (kernel_test ξ hψ).smooth).trans ?_
  rw [hw.mirror_dx]
  rfl

theorem Patch.modal_test (hw : Patch w) (he : ContDiff ℝ ∞ e) : Test (modal e w) := by
  have hs : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (e z.2:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (he.comp contDiff_snd)
  exact (show Patch (fun z => w z * (e z.2:ℂ)) from
    ⟨hw.smooth.mul hs,hw.compact.mul_right⟩).marginal_test

theorem Patch.modal_deriv (hw : Patch w) (he : ContDiff ℝ ∞ e) :
    deriv (modal e w) = modal e (dx w) := by
  have hs : ContDiff ℝ ∞ (fun y => (e y:ℂ)) := Complex.ofRealCLM.contDiff.comp he
  unfold modal moment
  simp_rw [mul_comm _ (e _:ℂ)]
  exact hw.weighted_deriv hs

theorem Patch.modal_row (hw : Patch w) (ξ : ℝ) (hψ : Test ψ) (he : ContDiff ℝ ∞ e) :
    moment (row ξ ψ w) e = slice ξ ψ (modal e w) := by
  have hs : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (e z.2:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (he.comp contDiff_snd)
  have ht : Patch (fun z => kernel ξ ψ z.1 * (w z * (e z.2:ℂ))) :=
    (show Patch (fun z => w z * (e z.2:ℂ)) from
      ⟨hw.smooth.mul hs,hw.compact.mul_right⟩).weight
      ((kernel_test ξ hψ).smooth.comp contDiff_fst)
  have hi := ht.smooth.continuous.integrable_of_hasCompactSupport
    (μ:=volume.prod volume) ht.compact
  unfold modal moment row slice
  simp_rw [← integral_mul_const,← integral_const_mul,mul_assoc]
  exact (integral_integral_swap hi).symm

#print axioms Patch.weighted_deriv
#print axioms Patch.mirror_dx
#print axioms Patch.row_test
#print axioms Patch.row_deriv
#print axioms Patch.modal_test
#print axioms Patch.modal_deriv
#print axioms Patch.modal_row
end Helmholtz.Instability.P1Strip
