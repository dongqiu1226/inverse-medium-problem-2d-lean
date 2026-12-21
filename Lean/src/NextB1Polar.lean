import NextB1Coarea
import HourEPolar

/-! The support disk in the inverse construction is larger than one.
Work first on the entire observation disk. Null sets are transferred
on two-dimensional incoming data times the flight variable; no angle
slice at a chosen interior point is declared absolutely continuous. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Polar (Coeffs)
open scoped Real ENNReal Topology ContDiff
set_option maxHeartbeats 2200000

variable {s : Survey} {n : Medium} {b r T : ℝ} {u : Rays} {τ : ExitTimes} {Q : Entry}

theorem pull_up (h : FlightArea n b T u τ Q) (hr : r ≤ b)
    (p : Fan → Prop) (hp : ∀ᵐ q ∂incomingMeasure b, p q) :
    ∀ᵐ x ∂diskArea r, ∀ᵐ θ ∂circle, p (Q x θ) := by
  obtain ⟨N,hN,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  let F : Fan → Plane → ℝ := fun q _ => N.indicator (fun _ => (1:ℝ)) q
  have hF : Measurable (Function.uncurry F) :=
    (measurable_const.indicator hm).comp measurable_fst
  obtain ⟨hi,he⟩ := h.change F hF
  have hq : ∀ᵐ q ∂incomingMeasure b, q ∉ N := by
    simpa only [ae_iff,not_not,ofPred_mem_eq] using h0
  have hz : flightIntegrand n u τ F =ᵐ[flightMeasure b T] 0 := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst
      (μ:=incomingMeasure b) (ν:=timeBand T)).ae hq] with q hq
    simp [flightIntegrand,F,indicator_of_notMem hq]
  have hI := hi.mp ((integrable_zero _ _ _).congr hz.symm)
  have hnn : 0 ≤ phaseIntegrand Q F := by
    intro y
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hzero := (integral_eq_zero_iff_of_nonneg hnn hI).mp
    (he.symm.trans ((integral_congr_ae hz).trans (integral_zero _ _)))
  apply ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hr)
  filter_upwards [Measure.ae_ae_of_ae_prod hzero] with x hx
  filter_upwards [hx] with θ hθ
  by_contra hn
  have hn' : Q x θ ∈ N := hN hn
  simp [phaseIntegrand,F,hn'] at hθ

def fanMap (s : Survey) (n : Medium) (x : Plane) (σ : Bool) (p : Fan) :=
  point n (actualFlow s.b) (s.entry n) (s.center n) x p.1 σ p.2

def fanDuration (s : Survey) (n : Medium) (x : Plane) (σ : Bool) (θ : ℝ) :=
  duration n (actualExit s.b) (s.entry n) (s.center n) x θ σ

structure PolarInput (s : Survey) (n : Medium) : Prop where
  flow : FullLiouville n s.b (actualFlow s.b) (actualExit s.b) (s.entry n)
  finite : ∃ T, ∀ᵐ q ∂incomingMeasure s.b, actualExit s.b n q ≤ T
  time : ∀ᵐ x ∂diskArea s.b, ∀ᵐ θ ∂circle,
    0 ≤ s.center n x θ ∧ s.center n x θ ≤ actualExit s.b n (s.entry n x θ)
  coordinates : ∀ᵐ x ∂diskArea s.b, ∀ σ : Bool,
    Coarea s.b n (fanMap s n x σ) (fanDuration s n x σ) (s.j n x)

theorem PolarInput.change (h : PolarInput s n) : DiskChangeE s n := by
  obtain ⟨T,ht⟩ := h.finite
  refine ⟨pull_up (h.flow.bounded ht).area s.hb.le,
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball s.hb.le) h.time,?_⟩
  apply ae_restrict_of_ae_restrict_of_subset (ball_subset_ball s.hb.le)
  filter_upwards [h.coordinates] with x hx σ
  exact ⟨(hx σ).nonzero,(hx σ).formula (s.hd.trans s.hb).le⟩

theorem PolarInput.center (h : PolarInput s n) :
    Through n (actualExit s.b) (s.entry n) (s.center n) :=
  ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (s.hd.trans s.hb).le) h.time

theorem PolarInput.interior (h : PolarInput s n) :
    InteriorPolar s.D n (actualFlow s.b) (actualExit s.b) (s.entry n) (s.center n) (s.j n) := by
  apply ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (s.hd.trans s.hb).le)
  filter_upwards [h.coordinates] with x hx σ
  exact ⟨(hx σ).nonzero,(hx σ).formula s.hb.le⟩

theorem PolarInput.record (h : PolarInput s n) {g : Coeffs}
    (hm : Measurable (Function.uncurry (s.j n)))
    (hj : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → s.j n x y = s.j n y x)
    (hi : OpticalIdentity s.D n (s.j n) g) : PolarRecord s n g :=
  ⟨h.flow,h.center,h.interior,hm,hj,hi⟩

#print axioms PolarInput.change
#print axioms PolarInput.record
end Helmholtz.Simple.Upper.Incoming.Boundary
end
