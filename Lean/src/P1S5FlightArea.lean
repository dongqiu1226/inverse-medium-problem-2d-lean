import P1S5Trace

/-!
Class C. Lemma 5.5, source/main.tex 1629–1642, 1667–1672.
Use Santaló on the full phase space. The time indicator is included
in the integrand, so all fibers live over one finite interval.
No boundedness, definition or representation of J is assumed.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal
set_option maxHeartbeats 1400000

abbrev timeBand (T : ℝ) := (volume : Measure ℝ).restrict (Icc 0 T)
abbrev flightMeasure (b T : ℝ) := (incomingMeasure b).prod (timeBand T)
abbrev diskArea (b : ℝ) := (volume : Measure Plane).restrict (ball (0:Plane) b)
abbrev phaseMeasure (b : ℝ) := (diskArea b).prod circle

def flightIntegrand (n : Medium) (u : Rays) (τ : ExitTimes) (F : (ℝ × ℝ) → Plane → ℝ)
    (p : (ℝ × ℝ) × ℝ) : ℝ :=
  (Icc 0 (τ n p.1)).indicator
    (fun t => F p.1 (u n p.1 t).1 / n.n (u n p.1 t).1) p.2

def phaseIntegrand (Q : Entry) (F : (ℝ × ℝ) → Plane → ℝ) (p : Plane × ℝ) :=
  F (Q p.1 p.2) p.1

/-- The quotient by n cancels the optical phase-space density. -/
structure FlightArea (n : Medium) (b T : ℝ) (u : Rays) (τ : ExitTimes) (Q : Entry) : Prop where
  duration_le : ∀ᵐ q ∂incomingMeasure b, τ n q ≤ T
  change : ∀ F : (ℝ × ℝ) → Plane → ℝ, Measurable (Function.uncurry F) →
    (Integrable (flightIntegrand n u τ F) (flightMeasure b T) ↔
      Integrable (phaseIntegrand Q F) (phaseMeasure b)) ∧
    (∫ p, flightIntegrand n u τ F p ∂flightMeasure b T) =
      ∫ p, phaseIntegrand Q F p ∂phaseMeasure b

def liftFlight (n : Medium) (u : Rays) (τ : ExitTimes) (f : Plane → ℝ) :=
  flightIntegrand n u τ (fun _ => f)

def rayIntegral (n : Medium) (u : Rays) (τ : ExitTimes) (f : Plane → ℝ) (q : ℝ × ℝ) :=
  ∫ t in Icc 0 (τ n q), f (u n q t).1 / n.n (u n q t).1

variable {b r T c : ℝ} {n : Medium} {u : Rays} {τ : ExitTimes} {Q : Entry}
  {f g : Plane → ℝ} {F : (ℝ × ℝ) → Plane → ℝ}

theorem finite_area (b : ℝ) : IsFiniteMeasure (diskArea b) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

theorem integral_pair {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a d : X → ℝ} (ha : MemLp a 2 μ) (hd : MemLp d 2 μ) :
    inner ℝ (ha.toLp a) (hd.toLp d) = ∫ x, a x * d x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp,hd.coeFn_toLp] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

theorem mean_square {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {a : X → ℝ} (ha : MemLp a 2 μ) :
    (∫ x, a x ∂μ)^2 ≤ μ.real univ * ∫ x, a x ^ 2 ∂μ := by
  have hd : MemLp (fun _ : X => (1:ℝ)) 2 μ := memLp_const _
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm
    (hd.toLp _) (ha.toLp _)) 2
  rw [sq_abs,mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    integral_pair hd ha,integral_pair hd hd,integral_pair ha ha] at h
  simpa only [one_mul,integral_const,smul_eq_mul,mul_one,pow_two] using h

theorem average_mem {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a : X × Y → ℝ} (ha : MemLp a 2 (μ.prod ν)) :
    MemLp (fun x => ∫ y, a (x,y) ∂ν) 2 μ := by
  have hi := ha.integrable_sq
  have hm := ha.aestronglyMeasurable.integral_prod_right'
  apply (memLp_two_iff_integrable_sq hm).mpr
  apply (hi.integral_prod_left.const_mul (ν.real univ)).mono' (hm.pow 2)
  filter_upwards [hi.prod_right_ae,(ha.integrable (by norm_num)).prod_right_ae] with x hx hg
  have hx' : MemLp (fun y => a (x,y)) 2 ν :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hx
  rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
  exact mean_square hx'

theorem FlightArea.lift_mem (h : FlightArea n b T u τ Q)
    (hf : Measurable f) (hl : MemLp f 2 volume) :
    MemLp (liftFlight n u τ f) 2 (flightMeasure b T) := by
  let : IsFiniteMeasure (diskArea b) := finite_area b
  have hi := (hl.restrict (ball (0:Plane) b)).integrable (by norm_num)
  have h₁ : Integrable (liftFlight n u τ f) (flightMeasure b T) :=
    (h.change (fun _ => f) (hf.comp measurable_snd)).1.mpr (hi.comp_fst circle)
  apply (memLp_two_iff_integrable_sq h₁.aestronglyMeasurable).mpr
  let a := fun x => f x ^ 2 / n.n x
  have ha : Measurable a := (hf.pow_const 2).div n.cont.measurable
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Plane) b).exists_bound_of_continuousOn
    (n.cont.inv₀ (fun x => (n.pos x).ne')).continuousOn
  have hi' : Integrable a (diskArea b) := by
    simp only [a,div_eq_mul_inv]
    apply (hl.integrable_sq.restrict (s:=ball (0:Plane) b)).mul_bdd
      (n.cont.inv₀ (fun x => (n.pos x).ne')).aestronglyMeasurable (c:=C)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hC x (ball_subset_closedBall hx)
  have he : (fun p => liftFlight n u τ f p ^ 2) = flightIntegrand n u τ (fun _ => a) := by
    funext p
    simp only [liftFlight,flightIntegrand,a,indicator]
    split <;> simp [pow_two]
    ring
  rw [he]
  exact (h.change (fun _ => a) (ha.comp measurable_snd)).1.mpr (hi'.comp_fst circle)

#print axioms finite_area
#print axioms integral_pair
#print axioms mean_square
#print axioms average_mem
#print axioms FlightArea.lift_mem
end Helmholtz.Interfaces.RayForms
end
