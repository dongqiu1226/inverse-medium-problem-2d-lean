import NextB1Polar
import NextB2Negative

/-! Santaló on the whole disk. First justify the angular average of
arbitrary incoming L² data. The bilinear formula below holds even
for tests supported outside the source disk. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Upper.Incoming.Boundary
open MeasureTheory Filter Set Metric
open scoped Real ENNReal
set_option maxHeartbeats 2000000

variable {s : Survey} {a : Medium} {T : ℝ}

abbrev Flight (s : Survey) (a : Medium) (T : ℝ) :=
  FlightArea a s.b T (actualFlow s.b) (actualExit s.b) (s.entry a)

theorem flight_exists (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) : ∃ T, Flight s a T := by
  obtain ⟨T,ht⟩ := h.finite
  exact ⟨T,(h.flow.bounded ht).area⟩

def pull (s : Survey) (a : Medium) (g : InData s.b) (p : Plane × ℝ) :=
  g (s.entry a p.1 p.2)

theorem pull_meas (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (g : InData s.b) : Measurable (pull s a g) :=
  (Lp.stronglyMeasurable g).measurable.comp h.flow.phase.fst

theorem pull_mem (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (g : InData s.b) :
    MemLp (pull s a g) 2 (phaseMeasure s.b) := by
  obtain ⟨T,ht⟩ := flight_exists h
  let F := fun (q : EndsE) (x : Plane) => g q^2*a.n x
  have hm : Measurable (Function.uncurry F) :=
    (((Lp.stronglyMeasurable g).measurable.comp measurable_fst).pow_const 2).mul
      (a.cont.measurable.comp measurable_snd)
  have he : flightIntegrand a (actualFlow s.b) (actualExit s.b) F =
      (flightDomain a (actualExit s.b)).indicator (fun p => g p.1^2) := by
    funext p
    simp only [flightDomain,flightIntegrand,F,indicator,mem_setOf_eq]
    split
    · exact mul_div_cancel_right₀ _ (a.pos _).ne'
    rfl
  have hi : Integrable (phaseIntegrand (s.entry a) F) (phaseMeasure s.b) := by
    apply (ht.change F hm).1.mp
    rw [he]
    exact ((Lp.memLp g).integrable_sq.comp_fst (timeBand T)).indicator h.flow.domain
  obtain ⟨L,hl⟩ := (isCompact_closedBall (0:Plane) s.b).exists_bound_of_continuousOn
    (a.cont.inv₀ (fun x => (a.pos x).ne')).continuousOn
  have hj : Integrable (fun p : Plane × ℝ => phaseIntegrand (s.entry a) F p *
      (a.n p.1)⁻¹) (phaseMeasure s.b) := by
    apply hi.mul_bdd ((a.cont.inv₀ (fun x => (a.pos x).ne')).comp
      continuous_fst).aestronglyMeasurable (c:=L)
    filter_upwards [(Measure.quasiMeasurePreserving_fst
      (μ:=diskArea s.b) (ν:=circle)).ae (ae_restrict_mem measurableSet_ball)] with p hp
    exact hl _ (ball_subset_closedBall hp)
  apply (memLp_two_iff_integrable_sq (pull_meas h g).aestronglyMeasurable).mpr
  refine hj.congr (Eventually.of_forall ?_)
  intro p
  change g (s.entry a p.1 p.2)^2*a.n p.1*(a.n p.1)⁻¹ = _
  rw [mul_inv_cancel_right₀ (a.pos _).ne']
  rfl

theorem angular_mem (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (g : InData s.b) :
    MemLp (angularE s a g) 2 (diskArea s.b) := by
  let : IsFiniteMeasure (diskArea s.b) := finite_area s.b
  exact average_mem (pull_mem h g)

theorem angular_meas (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (g : InData s.b) : Measurable (angularE s a g) :=
  ((pull_meas h g).stronglyMeasurable.integral_prod_right' (ν:=circle)).measurable

def rayRead (s : Survey) (a : Medium) (v : Contrast) :=
  opticalJ s.b (actualFlow s.b) (actualExit s.b) a v

theorem adjoint_pair (h : Flight s a T) {v : Contrast} {f : Plane → ℝ}
    (hf : Measurable f) (he : f =ᵐ[volume] (v : Plane → ℝ))
    (hs : ∀ x, s.b ≤ ‖x‖ → f x = 0) (g : InData s.b) :
    inner ℝ (rayRead s a v) g = ∫ x, f x*angularE s a g x := by
  let : IsFiniteMeasure (incomingMeasure s.b) := finite_incoming s.b
  have hm : Measurable (Function.uncurry (fun (q : EndsE) (x : Plane) => f x*g q)) :=
    (hf.comp measurable_snd).mul ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)
  obtain ⟨hi,he'⟩ := h.change _ hm
  rw [pair_lift] at hi he'
  have hI := (h.lift_mem hf ((Lp.memLp v).ae_eq he.symm)).integrable_mul
    ((Lp.memLp g).comp_fst (timeBand T))
  rw [integral_prod _ hI,integral_prod _ (hi.mp hI)] at he'
  refine Eq.trans ?_ (he'.trans ?_)
  · rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h.duration_le,h.optical_rep v hf he] with q hq hr
    simp only [Pi.mul_apply]
    rw [integral_mul_const,flight_integral q hq f,Real.inner_apply,rayRead,hr.2]
    rfl
  have hoff (x : Plane) (hx : x ∉ ball (0:Plane) s.b) : f x*angularE s a g x = 0 := by
    rw [hs x (by simpa [mem_ball] using hx),zero_mul]
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero hoff)
  apply integral_congr_ae
  filter_upwards with x
  simp only [phaseIntegrand,integral_const_mul,angularE]

def localized (s : Survey) (v : Contrast) (x : Plane) := cut s x*v x

theorem local_meas (s : Survey) (v : Contrast) : Measurable (localized s v) :=
  (cut_smooth s).continuous.measurable.mul (Lp.stronglyMeasurable _).measurable

theorem local_mem (s : Survey) (v : Contrast) : MemLp (localized s v) 2 volume := by
  refine (Lp.memLp v).of_le (local_meas _ _).aestronglyMeasurable ?_
  filter_upwards with x
  rw [localized,norm_mul,Real.norm_of_nonneg (cut_nonneg s x)]
  exact mul_le_of_le_one_left (norm_nonneg _) (cut_le s x)

def filtered (s : Survey) (v : Contrast) : Contrast := (local_mem s v).toLp _
def J (s : Survey) (a : Medium) (v : Contrast) := rayRead s a (filtered s v)
def back (s : Survey) (a : Medium) (g : InData s.b) (x : Plane) :=
  cut s x * angularE s a g x

theorem back_pair (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (v : Contrast) (g : InData s.b) :
    inner ℝ (J s a v) g = ∫ x, v x*back s a g x := by
  obtain ⟨T,ht⟩ := flight_exists h
  unfold J
  rw [adjoint_pair ht (v:=filtered s v) (local_meas s v) (local_mem s v).coeFn_toLp.symm
    (fun x hx => by rw [localized,cut_zero ((mid_lt s).le.trans (s.hb.le.trans hx)),zero_mul])]
  apply integral_congr_ae
  filter_upwards with x
  unfold localized back
  ring

end Helmholtz.Simple.Upper.HalfOrder
end
