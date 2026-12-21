import Helmholtz.P1S6TraceSupport

/-! Lemma 6.3, lines 2513–2555. Class C. The signed transport primitive solves the Hamilton equation on the whole base disk, with the endpoint term computed before localization. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

open MeasureTheory
variable {N b : ℝ}

def H (N b : ℝ) (a : Phase E → ℝ) (x : E × E) :=
  fderiv ℝ (a ∘ pin b) x (velocity (riesz E) M.r (M.Q N) b x)

theorem derivative_amplitude (N b : ℝ) (s : ℝ → Phase E → ℝ) (x : E × E)
    (hs : Continuous (s N)) :
    HasDerivAt (fun u => M.amplitude lee s N (pin b (M.frozen lee N b u x)))
      (s N (pin b x) - s N (pin b (M.frozen lee N b 19 x))) 0 := by
  let f := fun t => s N (pin b (M.frozen lee N b t x))
  have hc : Continuous f := hs.comp ((pin_cont b).comp
    ((M.frozen_smooth lee N b).comp (continuous_id.prodMk continuous_const)))
  have hd (a : ℝ) : HasDerivAt (fun u => ∫ t in (0:ℝ)..u, f t) (f a) a :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 a)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have h := (hd 0).sub ((hd (0 + 19)).scomp 0 ((hasDerivAt_id' (0:ℝ)).add_const 19))
  have he (u : ℝ) : M.amplitude lee s N (pin b (M.frozen lee N b u x)) =
      (∫ t in (0:ℝ)..u, f t) - (∫ t in (0:ℝ)..u+19, f t) := by
    unfold amplitude carry timeIntegral
    simp only [Function.comp_apply,M.pin_flow,M.frozen_group]
    change -(∫ t in (0:ℝ)..19, f (u+t)) = _
    rw [intervalIntegral.integral_comp_add_left, add_zero]
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 u) (hc.intervalIntegrable u (u+19))
    rw [← hsum]
    abel
  simp_rw [he]
  simpa only [Function.comp_def, f, zero_add, M.frozen_init, one_smul] using! h

variable (e : Fin 2 → E)

theorem coefficient_transport (hn : 1 ≤ N) (adm : M.Admissible N b) (m : ℕ)
    (x : E × E) (hx : ‖x.1‖ ≤ 4) :
    M.H N b (M.coefficient lee e m N) x = M.source lee e m N (pin b x) := by
  have hd := M.derivative_amplitude lee N b (M.source lee e m) x
    ((M.source_bound lee e m).smooth N hn).continuous
  rw [M.source_zero lee e adm m _ (M.terminal lee adm hx),sub_zero] at hd
  have hc := (contDiff_infty_iff_fderiv.mp ((M.coefficient_bound lee e m).smooth N hn)).1
  have ha : Differentiable ℝ (M.coefficient lee e m N ∘ pin b) :=
    hc.comp (fun y => (pin_jet b y).differentiableAt)
  have h := (ha (M.frozen lee N b 0 x)).hasFDerivAt.comp_hasDerivAt 0
    (M.frozen_ode lee N b 0 x)
  rw [M.frozen_init] at h
  exact h.unique hd

theorem coefficient_cancel (hn : 1 ≤ N) (adm : M.Admissible N b) (n : ℕ)
    (x : E × E) (hx : ‖x.1‖ ≤ 4) :
    M.H N b (M.coefficient lee e (n+1) N) x +
      ∑ j : Fin (n+1), M.D e (n+1-j.val) N (M.coefficient lee e j.val N) (pin b x) = 0 := by
  rw [M.coefficient_transport lee e hn adm _ x hx, source]
  exact neg_add_cancel _

#print axioms H
#print axioms derivative_amplitude
#print axioms coefficient_transport
#print axioms coefficient_cancel
end Model
end Helmholtz.Instability.P1Flow

