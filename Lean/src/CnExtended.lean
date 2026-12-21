import CnUnitArc
import CnClamp
import CnHessianSize

/-!
Appendix A, lines 2681–2699. Extend the two right hand sides by constant values at the endpoints, then take their primitives. This device gives ordinary two-sided derivatives on a compact interval, without solving the ODE there twice.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Evolution

def velocity (m : Fn) (x p : Plane) := (2/m x) • p

theorem velocity_cont {m : Fn} {C : ℝ} (hm : Bounds m C) (hc : Continuous m)
    {X P : ℝ → Plane} (hx : Continuous X) (hp : Continuous P) :
    Continuous (fun s ↦ velocity m (X s) (P s)) :=
  (continuous_const.div (hc.comp hx) (fun s ↦ (hm.pos _).ne')).smul hp

theorem force_component (m : Fn) (p : Plane) (i : Fin 2) :
    force m p i = (1/m p)*fderiv ℝ m p (basis i) := by
  rw [← proj_eval]
  exact force_inner m p (basis i)

theorem force_cont {m : Fn} {C : ℝ} (hm : Bounds m C) (hd : ContDiff ℝ 1 m) :
    Continuous (force m) := by
  have hq (i : Fin 2) : Continuous (fun x ↦ force m x i) := by
    simp_rw [force_component]
    exact (continuous_const.div hd.continuous (fun x ↦ (hm.pos _).ne')).mul
      ((hd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have he : force m = fun x ↦ pair (force m x 0) (force m x 1) :=
    funext (fun _ ↦ (pair_coordinates _).symm)
  rw [he]
  exact ((hq 0).smul continuous_const).add ((hq 1).smul continuous_const)

def prim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (t : ℝ) :=
  ∫ s in (0:ℝ)..t, f s

theorem prim_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (h : Continuous f) (t : ℝ) :
    HasDerivAt (prim f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem prim_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (h : Continuous f) : Continuous (prim f) :=
  continuous_iff_continuousAt.mpr fun t ↦ (prim_deriv h t).continuousAt

structure Curve (m : Fn) (T : ℝ) (X P : ℝ → Plane) : Prop where
  xcont : Continuous X
  pcont : Continuous P
  mass : ∀ t ∈ Icc 0 T, ‖P t‖^2 = m (X t)
  dx : ∀ t ∈ Icc 0 T, HasDerivAt X (velocity m (X t) (P t)) t
  dp : ∀ t ∈ Icc 0 T, HasDerivAt P (force m (X t)) t

variable {m : Fn} {C T : ℝ} {X P : ℝ → Plane}

theorem UnitArc.lift (h : UnitArc m T X P) (ht : 0 ≤ T)
    (hm : Bounds m C) (hd : ContDiff ℝ 1 m) :
    ∃ Y Q : ℝ → Plane, Curve m T Y Q ∧
      ∀ t ∈ Icc 0 T, Y t = X t ∧ Q t = P t := by
  let V := fun t ↦ velocity m (X (pin T t)) (P (pin T t))
  let U := fun t ↦ force m (X (pin T t))
  have hx : Continuous (X ∘ pin T) :=
    h.xcont.comp_continuous (pin_cont _) (pin_mem ht)
  have hp : Continuous (P ∘ pin T) :=
    h.pcont.comp_continuous (pin_cont _) (pin_mem ht)
  have hv : Continuous V := velocity_cont hm hd.continuous hx hp
  have hu : Continuous U := (force_cont hm hd).comp hx
  let Y := fun t ↦ X 0 + prim V t
  let Q := fun t ↦ P 0 + prim U t
  have hy (t : ℝ) (hs : t ∈ Icc 0 T) : Y t = X t := by
    apply Eq.trans _ (h.move _ hs).symm
    apply congrArg (X 0 + ·)
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hs.1]
    intro s hₛ
    have hi : s ∈ Icc 0 T := ⟨hₛ.1,hₛ.2.trans hs.2⟩
    simp only [V,pin_identity hi,velocity]
  have hq (t : ℝ) (hs : t ∈ Icc 0 T) : Q t = P t := by
    apply Eq.trans _ (h.force_eq _ hs).symm
    apply congrArg (P 0 + ·)
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hs.1]
    intro s hₛ
    have hi : s ∈ Icc 0 T := ⟨hₛ.1,hₛ.2.trans hs.2⟩
    simp only [U,pin_identity hi]
  refine ⟨Y,Q,⟨continuous_const.add (prim_cont hv),continuous_const.add (prim_cont hu),
    ?_,?_,?_⟩,fun t hs ↦ ⟨hy t hs,hq t hs⟩⟩
  · intro t hs
    rw [hy t hs,hq t hs,h.mass t hs]
  · intro t hs
    rw [hy t hs,hq t hs]
    simpa only [V,pin_identity hs] using (prim_deriv hv t).const_add (X 0)
  · intro t hs
    rw [hy t hs]
    simpa only [U,pin_identity hs] using (prim_deriv hu t).const_add (P 0)

#print axioms velocity_cont
#print axioms force_component
#print axioms force_cont
#print axioms prim_deriv
#print axioms prim_cont
#print axioms UnitArc.lift

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
