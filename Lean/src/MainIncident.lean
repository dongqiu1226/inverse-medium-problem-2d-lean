import WFB3FinishForward
import CnIncidentEquation
import CnPhysicalRows
import CnGrafTheorem
import HourDCanonical
import HourDConvention
import CnOutside

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Helmholtz.HourD.B8
open Helmholtz.Data Helmholtz.Acoustic Helmholtz.Direct.Comparison
open Helmholtz.WaveWindow.Control
open Helmholtz.Simple.Diff.Regularization (FixedIncident)
open Helmholtz.Paper.SmoothRows (rawForced)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball)
open Helmholtz.Concentration.Virial (flatOutside)
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 1024

def InteriorC2 : Prop :=
  ∀ (m : Plane → ℝ) (u f : Plane → ℂ) (k : ℝ),
    ContDiff ℝ 1 m → Continuous u → ContDiff ℝ 1 f → rawForced k m u f →
    ContDiff ℝ 2 u ∧ ∀ x, laplacian u x + (k:ℂ)^2 * (m x:ℂ) * u x = -f x

theorem normal_direction (θ : ℝ) : normalAt θ = direction θ := by
  rw [direction_eq]
  ext i
  fin_cases i <;> simp [normalAt, Helmholtz.Concentration.basisVec,
    Helmholtz.Optimality.AngularParity.Disk.axis]

theorem strong_out {m : Plane → ℝ} {k : ℝ} {v F : Plane → ℂ}
    (g : ClassicalGreen) (h : OutgoingDisk m v F k 2) : outgoing k v := by
  obtain ⟨A,hA,b⟩ := g.expansion v k 3 (g.regular m v F k 2 3 h (by norm_num)) h.outgoing
  intro ε he
  filter_upwards [b,eventually_gt_atTop (max 1 (A/ε^2))] with r hr hR θ
  have hr1 : 1 < r := (le_max_left _ _).trans_lt hR
  have h0 : 0 < r := by linarith
  have hlt := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp ((le_max_right _ _).trans_lt hR)
  have hθ := (hr θ).2
  unfold outgoingError atCircle dr at hθ
  rw [normal_direction] at hθ
  apply lt_of_pow_lt_pow_left₀ 2 he.le
  rw [mul_pow,Real.sq_sqrt h0.le]
  refine lt_of_mul_lt_mul_left ?_ h0.le
  apply lt_of_le_of_lt _ (show A < r*ε^2 by linarith)
  apply le_trans _ hθ
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr1.le)]

def forcing (a : Data.Medium) (k θ : ℝ) (x : Plane) :=
  (k:ℂ)^2 * ((a.n x:ℂ)-1) * incident k θ x

theorem fixed_incident {H : Radial.Profile} (c : ClassicalFacts H)
    (reg : InteriorC2) : FixedIncident := by
  intro a ha k hk θ
  have hp : ContDiff ℝ 2 (incident k θ) := by rw [incident_eq];exact incident_smooth _ _
  have hs : ContDiff ℝ 1 (forcing a k θ) := by
    have h1 : ContDiff ℝ 1 (incident k θ) := hp.of_le (by norm_num)
    unfold forcing
    have hm : ContDiff ℝ 1 (fun x => (a.n x : ℂ)) := Complex.ofRealCLM.contDiff.comp ha
    exact (contDiff_const.mul (hm.sub contDiff_const)).mul h1
  have hz (x : Plane) (hx : 1 ≤ ‖x‖) : forcing a k θ x = 0 := by
    simp [forcing,a.exterior x hx]
  have hc : HasCompactSupport (forcing a k θ) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:Plane) 1)
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx
    exact hz x hx.le
  have hm : MemLp (forcing a k θ) 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
  have hf : flatOutside a.n (3/2) := fun x hx => a.exterior x (by linarith)
  obtain ⟨R,hR,_⟩ := canonical_exists c.nicholson c.relations c.green c.unique ha a.pos hf hk
    (by norm_num : (3:ℝ)/2 < 2)
  obtain ⟨v,F,hv,hF,_⟩ := hR (hm.toLp _)
  have he : F =ᵐ[volume] forcing a k θ := by
    filter_upwards [hF,hm.coeFn_toLp] with x hx hy
    rw [hx]
    by_cases h : x ∈ ball 2
    · rw [indicator_of_mem h];exact hy
    rw [indicator_of_notMem h]
    simp only [ball,Metric.mem_ball,dist_zero_right,not_lt] at h
    exact (hz x (by linarith)).symm
  have hw : rawForced k a.n v (forcing a k θ) := by
    intro φ hφ ht
    apply zeroTest.change (hv.weak φ hφ ht)
    filter_upwards [he] with x hx
    rw [hx]
  obtain ⟨hd,hpde⟩ := reg _ _ _ _ ha hv.continuousU hs hw
  have ht : ContDiff ℝ 2 (incident k θ + v) := hp.add hd
  refine ⟨v,ht,hd,strong_out c.integration hv,?_⟩
  intro x
  have hb := laplace_sub ht hd x
  rw [add_sub_cancel_right,laplace_eq ht,laplace_eq hd] at hb
  have hi : Direct.Acoustic.laplace (incident k θ) x = -(k:ℂ)^2 * incident k θ x := by
    rw [incident_eq,laplace_inc]
  rw [hi] at hb
  have h := hpde x
  unfold forcing at h
  rw [Pi.add_apply]
  linear_combination h - hb

#print axioms fixed_incident
end Helmholtz.HourD.B8
end
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Helmholtz.HourD.B8
open Helmholtz.Data Helmholtz.Acoustic Helmholtz.Direct.Comparison
open Helmholtz.WaveWindow.Control
open Helmholtz.Simple.Diff.Regularization (FixedIncident)
open Helmholtz.Paper.SmoothRows (rawForced)
set_option maxHeartbeats 1600000

/-- Distributional interior regularity for the ordinary negative Laplacian.
No frequency, medium, scattering assumption or uniform norm estimate occurs here. -/
def PoissonRegularity : Prop :=
  ∀ u g : Plane → ℂ, Continuous u → Continuous g → rawForced 0 1 u g →
    ContDiff ℝ 1 u ∧ (ContDiff ℝ 1 g →
      ContDiff ℝ 2 u ∧ ∀ x, laplacian u x = -g x)

theorem interior (p : PoissonRegularity) : InteriorC2 := by
  intro m u f k hm hu hf h
  let a : Plane → ℂ := fun x => (k:ℂ)^2 * (m x : ℂ)
  have ha : ContDiff ℝ 1 a :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hm)
  have H : rawForced 0 1 u (f + a * u) := by
    intro φ hφ ht
    apply zeroTest.change (h φ hφ ht)
    filter_upwards with x
    simp only [Pi.add_apply,Pi.mul_apply,a,Complex.ofReal_zero]
    ring
  obtain ⟨h1,h2⟩ := p u _ hu (hf.continuous.add (ha.continuous.mul hu)) H
  obtain ⟨h3,h4⟩ := h2 (hf.add (ha.mul h1))
  refine ⟨h3,fun x => ?_⟩
  rw [h4]
  simp only [Pi.add_apply,Pi.mul_apply,a]
  ring

theorem fixed_from_poisson {H : Radial.Profile} (c : ClassicalFacts H)
    (reg : PoissonRegularity) : FixedIncident := fixed_incident c (interior reg)
#print axioms fixed_from_poisson
end Helmholtz.HourD.B8
end
