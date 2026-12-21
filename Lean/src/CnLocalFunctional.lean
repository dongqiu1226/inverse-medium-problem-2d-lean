import CnTrimDisk

/-!
Represent each weak test as a continuous complex-linear functional on
L². The test is conjugated once in the representing vector. The pairing
itself remains bilinear. All functionals have support on their own disk.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent

open Helmholtz.WaveWindow.FirstWave.PlanarTests (mult mult_ae mult_bound multField)


variable {r : ℝ} {φ : Field} {u v : Space} {i : Fin 2}

def TestOn (r : ℝ) (φ : Field) :=
  Continuous φ ∧ ∀ x, r ≤ ‖x‖ → φ x = 0

theorem Here.test (h : Here r φ) : TestOn r φ :=
  ⟨h.1.continuous,fun _ hx ↦ (vanishing_test h hx).1⟩

theorem Here.gradient (h : Here r φ) (i : Fin 2) : TestOn r (dx i φ) :=
  ⟨(dx_smooth _ h.1).continuous,fun _ hx ↦ h.dx_zero hx i⟩

theorem Here.negative (h : Here r φ) : TestOn r (-lap φ) := by
  have he : lap φ = dx 0 (dx 0 φ)+dx 1 (dx 1 φ) := funext (lap_dx h.1)
  refine ⟨?_,fun x hx ↦ by simp [(vanishing_test h hx).2]⟩
  rw [he]
  exact ((dx_smooth _ (dx_smooth _ h.1)).continuous.add
    (dx_smooth _ (dx_smooth _ h.1)).continuous).neg

def TestOn.action (h : TestOn r φ) : Space →L[ℂ] ℂ :=
  innerSL ℂ (onBall r (fun x ↦ conj (φ x)) (continuous_star.comp h.1))

theorem TestOn.integrable (h : TestOn r φ) (u : Space) :
    Integrable (fun x ↦ u x*φ x) := by
  apply (local_product h.1 u h.2).1.mono'
    ((Lp.aestronglyMeasurable u).mul h.1.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul,mul_comm]

theorem TestOn.eval (h : TestOn r φ) (u : Space) :
    h.action u = ∫ x, u x*φ x := by
  have hc : Continuous (fun x ↦ conj (φ x)) := continuous_star.comp h.1
  change inner ℂ (onBall r _ hc) u = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ball_ae r _ hc] with x hx
  rw [hx]
  by_cases hm : x ∈ ball r
  · simp [hm,RCLike.inner_apply',mul_comm]
  · have hz := h.2 x (le_of_not_gt (fun he ↦ hm (mem_ball.mpr he)))
    simp [hm,RCLike.inner_apply',hz]

def InGraph (r : ℝ) (u v : Field) :=
  ∀ φ, Here r φ → zeroTest (fun x ↦ u x*(-lap φ x)-v x*φ x)

theorem graph_iff :
    InGraph r u v ↔ ∀ φ, ∀ h : Here r φ, h.negative.action u = h.test.action v := by
  have he (φ) (h : Here r φ) :
      zeroTest (fun x ↦ u x*(-lap φ x)-v x*φ x) ↔
        h.negative.action u = h.test.action v := by
    have ha := h.negative.integrable u
    have hb := h.test.integrable v
    rw [h.negative.eval,h.test.eval,← sub_eq_zero,← integral_sub ha hb]
    exact ⟨fun hh ↦ hh.2,fun hh ↦ ⟨ha.sub hb,hh⟩⟩
  exact ⟨fun h φ hp ↦ (he _ hp).mp (h φ hp),fun h φ hp ↦ (he _ hp).mpr (h φ hp)⟩

theorem partial_iff :
    WeakPartial r i u v ↔
    ∀ φ, ∀ h : Here r φ, (h.gradient i).action u + h.test.action v = 0 := by
  have he (φ) (h : Here r φ) :
      zeroTest (fun x ↦ u x*dx i φ x+v x*φ x) ↔
        (h.gradient i).action u + h.test.action v = 0 := by
    have ha := (h.gradient i).integrable u
    have hb := h.test.integrable v
    rw [(h.gradient i).eval,h.test.eval,← integral_add ha hb]
    exact ⟨fun hh ↦ hh.2,fun hh ↦ ⟨ha.add hb,hh⟩⟩
  exact ⟨fun h φ hp ↦ (he _ hp).mp (h φ hp),fun h φ hp ↦ (he _ hp).mpr (h φ hp)⟩

#print axioms Here.test
#print axioms Here.gradient
#print axioms Here.negative
#print axioms TestOn.integrable
#print axioms TestOn.eval
#print axioms graph_iff
#print axioms partial_iff

end Helmholtz.Direct.Comparison
end
