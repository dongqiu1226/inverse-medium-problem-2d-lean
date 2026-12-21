import HourBCalibration

/-! Lemma 5.3. Recover the normalized Santaló formula directly from
the change of variables used in Lemma 5.5. The phase density n and
the Jacobian of the affine change of time are both kept explicit. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.OpticalVariation
open Helmholtz.Simple.Rigidity (circulation)
open MeasureTheory Set Metric Filter
open scoped Real Topology
set_option maxHeartbeats 1800000

variable {n : Medium} {b T : ℝ} {Q : Entry} {q : ℝ × ℝ} {S : Set Medium}

/-- A continuous extension suffices. Clipping at the boundary avoids assigning
a discontinuous test at the entry and exit times. -/
theorem extend_disk (hb : 0 < b) {f : Plane → ℝ} (hf : ContinuousOn f (disk b)) :
    ∃ g : Plane → ℝ, Continuous g ∧ EqOn g f (disk b) := by
  let p := fun x : Plane ↦ (b / max b ‖x‖) • x
  have hp : Continuous p :=
    (continuous_const.div (continuous_const.max continuous_norm)
      (fun x ↦ (hb.trans_le (le_max_left _ _)).ne')).smul continuous_id
  have hm (x : Plane) : p x ∈ disk b := by
    have hx := hb.trans_le (le_max_left b ‖x‖)
    rw [disk,mem_closedBall,dist_zero_right]
    unfold p
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg hb.le hx.le),div_mul_eq_mul_div]
    exact (div_le_iff₀ hx).mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le)
  refine ⟨f ∘ p,hf.comp_continuous hp hm,?_⟩
  intro x hx
  rw [disk,mem_closedBall,dist_zero_right] at hx
  simp [p,max_eq_left hx,hb.ne']

theorem entrance_measure (b : ℝ) : Rigidity.entrance b = incomingMeasure b := by
  rw [incomingMeasure,incomingWindow,Measure.volume_eq_prod,← Measure.prod_restrict,
    restrict_Ico_eq_restrict_Ioc,Measure.restrict_congr_set Ioo_ae_eq_Ioc] <;> rfl

theorem flight.mass (h : flight n b q) (hb : 1 < b) {f g : Plane → ℝ}
    (hg : EqOn g f (disk b)) :
    Rigidity.inflow n.n (normalized b n) f q =
      rayIntegral n (actualFlow b) (actualExit b) (fun x ↦ n.n x*g x) q := by
  let z := fun t ↦ (actualFlow b n q t).1
  let a := fun t ↦ n.n (z t)*g (z t) / n.n (z t)
  have hv := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) a (actualExit b n q)
  rw [mul_zero,mul_one,intervalIntegral.integral_of_le h.positive.le,
    ← integral_Icc_eq_integral_Ioc,smul_eq_mul,← intervalIntegral.integral_const_mul] at hv
  refine Eq.trans ?_ hv
  unfold Rigidity.inflow Rigidity.rayMass
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp only
  rw [h.speed ht]
  let y := normalized b n q.1 q.2 t
  change f y * _ = _ * (n.n y * g y / n.n y)
  rw [hg (h.resident hb ht),mul_div_cancel_left₀ _ (n.pos y).ne',mul_comm]

theorem circle_volume : circle.real univ = 2*π := by
  simp [Real.pi_pos.le,circle,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*π)]

theorem santalo_normalized (ho : OpticalRays S b (actualFlow b) (actualExit b))
    (hn : n ∈ S) (h : FlightArea n b T (actualFlow b) (actualExit b) Q) :
    Rigidity.SantaloFormula b n.n (normalized b n) := by
  intro f hf
  rw [entrance_measure]
  letI : IsFiniteMeasure (incomingMeasure b) := finite_incoming b
  obtain ⟨g,hg,he⟩ := extend_disk (zero_lt_one.trans ho.1) hf
  let a := fun x ↦ n.n x * g x
  have ha : Continuous a := n.cont.mul hg
  have hi : Integrable a (diskArea b) :=
    (ha.continuousOn.integrableOn_compact (isCompact_closedBall (0:Plane) b)).mono_set
      ball_subset_closedBall
  obtain ⟨hiff,hchange⟩ := h.change (fun _ ↦ a) (ha.measurable.comp measurable_snd)
  have hj : Integrable (phaseIntegrand Q (fun _ ↦ a)) (phaseMeasure b) := hi.comp_fst circle
  have hl : Integrable (liftFlight n (actualFlow b) (actualExit b) a) (flightMeasure b T) :=
    hiff.mpr hj
  have heq : Rigidity.inflow n.n (normalized b n) f =ᵐ[incomingMeasure b]
      (fun q ↦ ∫ t, liftFlight n (actualFlow b) (actualExit b) a (q,t) ∂timeBand T) := by
    filter_upwards [h.duration_le,ae_restrict_mem
      (show MeasurableSet (incomingWindow b) from measurableSet_Ico.prod measurableSet_Ioo)]
      with q hq hx
    have hp : flight n b q := (ho.2 n hn).2 q hx
    rw [flight_integral q hq a]
    exact hp.mass ho.1 he
  refine ⟨hl.integral_prod_left.congr heq.symm,?_⟩
  rw [integral_congr_ae heq,← integral_prod _ hl]
  refine hchange.trans ?_
  rw [integral_prod _ hj]
  simp only [phaseIntegrand,integral_const,smul_eq_mul,circle_volume,integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact congrArg (n.n x * ·) (he (ball_subset_closedBall hx))

#print axioms santalo_normalized
end Helmholtz.Simple.Upper.Incoming
end
