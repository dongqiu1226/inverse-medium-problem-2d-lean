import Helmholtz.P1S6FlowGroup
import Helmholtz.P1Symbol
import Helmholtz.P1S6EnergyLaw

/-! Lemma 6.3, lines 2513–2555. Class C. Restrict to a fixed regular energy strip. Construct the ray system required by the transport recursion from the physical ODE. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {r q : E → ℝ} {b : ℝ}

open P1Transport

def RingShell (r q : E → ℝ) (b : ℝ) := {x : E × E | |energy r q b x| ≤ 1/8}

theorem velocity_smooth (hr : ContDiff ℝ ∞ r) (hq : ContDiff ℝ ∞ q) (b : ℝ) :
    ContDiff ℝ ∞ (velocity (riesz E) r q b) := by
  have a := (riesz E).contDiff.comp (contDiff_infty_iff_fderiv.mp hr).2
  have d := (riesz E).contDiff.comp (contDiff_infty_iff_fderiv.mp hq).2
  exact ((contDiff_const (c:=(2:ℝ))).smul contDiff_snd).prodMk
    ((a.comp contDiff_fst).add ((contDiff_const (c:=b)).smul (d.comp contDiff_fst)))

variable {φ : ℝ → E × E → E × E}
    (hr : ContDiff ℝ ∞ r) (hq : ContDiff ℝ ∞ q)
    (init : ∀ x, φ 0 x = x)
    (ode : ∀ t x, HasDerivAt (fun s => φ s x) (velocity (riesz E) r q b (φ t x)) t)

include hr hq init ode in
theorem shell_invariant (t : ℝ) {x : E × E} (hx : x ∈ RingShell r q b) :
    φ t x ∈ RingShell r q b := by
  have h := energy_constant (contDiff_infty_iff_fderiv.mp hr).1
    (contDiff_infty_iff_fderiv.mp hq).1 (fun s => ode s x) t 0
  rw [init] at h
  change |energy r q b (φ t x)| ≤ _
  rwa [h]

theorem shell_bounds (upper : ∀ z, medium r q b z ≤ 1)
    (lower : ∀ z, 1 ≤ 2*medium r q b z + inner ℝ z (push r q b z))
    (x : RingShell r q b) :
    1/2 ≤ inner ℝ x.val.1 (push r q b x.val.1) + 2 * ‖x.val.2‖^2 ∧ ‖x.val.2‖ ≤ 2 := by
  have h : |energy r q b x.val| ≤ 1/8 := x.property
  unfold energy at h
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  constructor
  · linarith [lower x.val.1]
  · nlinarith [upper x.val.1]

def makeRays (hc : Continuous (Function.uncurry φ))
    (upper : ∀ z, medium r q b z ≤ 1)
    (lower : ∀ z, 1 ≤ 2*medium r q b z + inner ℝ z (push r q b z)) :
    Rays (RingShell r q b) E where
  Φ t x := ⟨φ t x.val, shell_invariant hr hq init ode t x.property⟩
  pos x := x.val.1
  mom x := x.val.2
  force x := push r q b x.val.1
  id x := Subtype.ext (init x.val)
  group t u x := Subtype.ext (autonomous_group (velocity_smooth hr hq b) init ode t u x.val)
  flow := (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  coord := continuous_subtype_val.fst
  dz x t := (ode t x.val).fst
  dp x t := (ode t x.val).snd
  escape x := (shell_bounds upper lower x).1
  speed x := (shell_bounds upper lower x).2

#print axioms RingShell
#print axioms velocity_smooth
#print axioms shell_invariant
#print axioms shell_bounds
#print axioms makeRays
end Helmholtz.Instability.P1Flow

