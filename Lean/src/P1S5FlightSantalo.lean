import P1S5FlightMap

/-!
Class C. Lemma 5.5, source/main.tex 1633–1642, 1667–1673.
Use product-space Santaló first with an indicator of an incoming
null set, then with the product of an interior source and arbitrary
L² incoming data. Neither pullback of a null set nor a polarized
adjoint identity is assumed.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal
set_option maxHeartbeats 1400000

variable {b r T c : ℝ} {n : Medium} {u : Rays} {τ : ExitTimes} {Q : Entry}
  {f g : Plane → ℝ} {F : (ℝ × ℝ) → Plane → ℝ}

theorem FlightArea.pullback (h : FlightArea n b T u τ Q) (hb : 1 ≤ b) :
    PullbackNull b Q := by
  intro p hp
  obtain ⟨N,hN,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  let F : (ℝ × ℝ) → Plane → ℝ := fun q _ => N.indicator (fun _ => (1:ℝ)) q
  have hF : Measurable (Function.uncurry F) :=
    (measurable_const.indicator hm).comp measurable_fst
  obtain ⟨hi,he⟩ := h.change F hF
  have hq : ∀ᵐ q ∂incomingMeasure b, q ∉ N := by simpa only [ae_iff,not_not,ofPred_mem_eq] using h0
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
  apply ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hb)
  filter_upwards [Measure.ae_ae_of_ae_prod hzero] with x hx
  filter_upwards [hx] with θ hθ
  by_contra hn
  have hn' : Q x θ ∈ N := hN hn
  simp [phaseIntegrand,F,hn'] at hθ

theorem pair_lift (n : Medium) (u : Rays) (τ : ExitTimes) (f : Plane → ℝ)
    (g : ℝ × ℝ → ℝ) :
    flightIntegrand n u τ (fun q x => f x * g q) =
      liftFlight n u τ f * (fun p => g p.1) := by
  funext p
  simp only [flightIntegrand,liftFlight,indicator,Pi.mul_apply]
  split <;> ring

theorem FlightArea.santalo (h : FlightArea n b T u τ Q) (hb : 1 ≤ b) :
    Santalo n b u τ Q := by
  intro f hf hL hs g
  let : IsFiniteMeasure (incomingMeasure b) := finite_incoming b
  have hm : Measurable (Function.uncurry (fun (q : ℝ × ℝ) (x : Plane) => f x * g q)) :=
    (hf.comp measurable_snd).mul ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)
  obtain ⟨hi,he⟩ := h.change _ hm
  rw [pair_lift] at hi he
  have hI := (h.lift_mem hf hL).integrable_mul ((Lp.memLp g).comp_fst (timeBand T))
  rw [integral_prod _ hI,integral_prod _ (hi.mp hI)] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [h.duration_le] with q hq
    simp only [Pi.mul_apply]
    rw [integral_mul_const,flight_integral q hq f]
    rfl
  let A := fun x => f x * (∫ θ, g (Q x θ) ∂circle)
  have hoff (x : Plane) (hx : x ∉ D) : A x = 0 := by
    have h₁ : 1 ≤ ‖x‖ := by simpa [D,mem_ball] using hx
    simp [A,hs x h₁]
  have h₁ : (∫ x, A x ∂area) = ∫ x, A x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hoff
  have h₂ : (∫ x, A x ∂diskArea b) = ∫ x, A x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hoff x (fun h => hx (ball_subset_ball hb h)))
  refine Eq.trans ?_ (h₂.trans h₁.symm)
  apply integral_congr_ae
  filter_upwards with x
  simp only [phaseIntegrand,A,integral_const_mul]

#print axioms FlightArea.pullback
#print axioms pair_lift
#print axioms FlightArea.santalo
end Helmholtz.Interfaces.RayForms
end
