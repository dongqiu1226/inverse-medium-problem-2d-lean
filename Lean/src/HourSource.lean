import HourDVolume
import HourDWeak
import ModeAssembly

/- Free source in §6. A C² radiating solution is first identified in
   physical coordinates, without assuming a perturbed Green representation.
   Only the existence of the classical exterior expansion is used below.
   Its coefficient is identified by the actual outgoing volume potential. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Direct.Comparison Helmholtz.HourD
open Helmholtz.Nontrapping (chart)
open Helmholtz.Optimality.AngularParity (farConstant turn)
open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas farGreen)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk unit_green)
open Helmholtz.Direct.Acoustic (inc laplace)
open Helmholtz.Paper.SmoothRows (rawForced)
open Helmholtz.WaveWindow.Control (homogeneous_difference)
open Helmholtz.Concentration.LocalResolvent
namespace Helmholtz.Instability.P1HS.Cone.Source
local notation "Pt" => Helmholtz.Data.Plane
local notation "ray" => Helmholtz.Optimality.AngularParity.Disk.axis

/-- Classical exterior Helmholtz expansion, Colton–Kress, direct scattering
    theory. No coefficient formula, error constant or medium family is given. -/
def ExteriorExpansion : Prop :=
  ∀ k : ℝ, 0 < k → ∀ v : Pt → ℂ, ContDiff ℝ 2 v → Acoustic.outgoing k v →
    (∀ x, 1 < ‖x‖ → Acoustic.laplacian v x + (k:ℂ)^2 * v x = 0) →
    ∃ p : ℝ → ℂ, Acoustic.expansion k v p

def forcing (k : ℝ) (g : ℂ → ℂ) (x : Pt) := (k:ℂ)^2 * g (chart x)

variable {k : ℝ} {H : Radial.Profile} {g : ℂ → ℂ} {v : Pt → ℂ}

theorem inside (hg : ∀ z, 1/2 < ‖z‖ → g z = 0) (k : ℝ) : InUnit (forcing k g) := by
  intro x hx
  rw [forcing,hg _ (by rw [chart.norm_map]; linarith),mul_zero]

theorem scattered {θ : ℝ}
    (hw : ContDiff ℝ 2 (Acoustic.incident k θ + v)) (hv : ContDiff ℝ 2 v)
    (he : ∀ x, Acoustic.laplacian (Acoustic.incident k θ + v) x +
      (k:ℂ)^2*(Acoustic.incident k θ + v) x = -(k:ℂ)^2 * g (chart x)) :
    ∀ x, residual 1 k v x = -forcing k g x := by
  let w := Acoustic.incident k θ + v
  have hinc : Acoustic.incident k θ = inc k θ := incident_eq k θ
  have e : v = w - inc k θ := by unfold w; rw [hinc]; abel
  intro x
  have hl : laplace v x = laplace w x - laplace (inc k θ) x := by
    exact (congrArg (fun a => laplace a x) e).trans (laplace_sub hw (incident_smooth k θ) x)
  have hp := he x
  rw [Helmholtz.Direct.Comparison.residual,hl,laplace_inc,Pi.one_apply,Complex.ofReal_one,forcing]
  unfold w
  rw [laplace_eq hw,← hinc]
  simp only [Pi.add_apply] at hp ⊢
  linear_combination hp

theorem identify (c : ClassicalFacts H) (hk : 0 < k)
    (hv : ContDiff ℝ 2 v) (ho : Acoustic.outgoing k v)
    (hc : Continuous g) (hg : ∀ z, 1/2 < ‖z‖ → g z = 0)
    (he : ∀ x, residual 1 k v x = -forcing k g x) :
    v = freeField H k (forcing k g) := by
  have hcont : Continuous (forcing k g) :=
    continuous_const.mul (hc.comp chart.continuous)
  have hsup : HasCompactSupport (forcing k g) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:Pt) 1)
    intro x hx
    simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hx
    exact inside hg k x hx.le
  obtain ⟨h₁,h₂,h₃⟩ := c.green k hk _ (hcont.memLp_of_hasCompactSupport hsup) hsup
  apply sub_eq_zero.mp
  exact c.unique 1 contDiff_const (fun _ => zero_lt_one) (fun _ _ => rfl) _ hk _
    (hv.continuous.sub h₁)
    (homogeneous_difference (classical_forced hv he) h₂ (ae_of_all _ fun _ => rfl))
    ((sommerfeld_radiates hv ((outgoing_eq hv k).mp ho)).sub h₃)

theorem existing (expansion : ExteriorExpansion) (hk : 0 < k)
    (hv : ContDiff ℝ 2 v) (ho : Acoustic.outgoing k v)
    (hg : ∀ z, 1/2 < ‖z‖ → g z = 0)
    (he : ∀ x, residual 1 k v x = -forcing k g x) :
    ∃ p : ℝ → ℂ, Acoustic.expansion k v p := by
  apply expansion k hk v hv ho
  intro x hx
  have h := he x
  rw [inside hg k x hx.le,neg_zero,Helmholtz.Direct.Comparison.residual,laplace_eq hv,Pi.one_apply,Complex.ofReal_one,mul_one] at h
  exact h

end Helmholtz.Instability.P1HS.Cone.Source
end
