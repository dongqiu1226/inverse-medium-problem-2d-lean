import P1S5EndpointVariation
import P1S5JacobiFiber

/-!
Class C. Lemma 5.5, source/main.tex 1678–1684.
The bound for the difference of differentiated traces is obtained
directly on physical rays and then expressed in Fourier coordinates.
No density statement about boundary derivatives is required here.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel
open MeasureTheory Set Metric Filter FourierTransform
open scoped Topology ContDiff
set_option maxHeartbeats 1700000

variable {f g : Plane → ℝ} {v w : Contrast} {U V : State}

variable {b T c : ℝ} {n : Medium} {u : Rays} {τ : ExitTimes} {Q : Entry}
variable {E : EndpointChange b} {G : Test 1 → OutData b} {J : Contrast → InData b}

def tangentConstant (E : EndpointChange b) (T M c : ℝ) :=
  E.C * ((timeBand T).real univ * (M / c))

theorem EndpointVariation.energy (H : EndpointVariation E G J n u τ)
    (ha : FlightArea n b T u τ Q) (hc : 0 < c) (hn : ∀ x, c ≤ n.n x)
    {i j : Test 1} (hf : TestSource f i.val) (hg : TestSource g j.val)
    (hu : HOneCoordinate (i.val-j.val) U) :
    ‖G i - G j‖^2 ≤ (tangentConstant E T H.M c * circle.real univ * 3) * ‖U‖^2 := by
  let : IsFiniteMeasure (incomingMeasure b) := finite_incoming b
  obtain ⟨hi,he⟩ := mass_integral ha (hf.sub hg) hu
  have hk : 0 ≤ tangentConstant E T H.M c :=
    mul_nonneg E.pos.le (mul_nonneg measureReal_nonneg (div_nonneg H.pos.le hc.le))
  rw [H.rows.change_energy]
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left he hk) (le_of_eq (by ring)))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall (fun q =>
    mul_nonneg (E.bound q).1 (sq_nonneg _))) (hi.integral_prod_left.const_mul _) ?_
  · filter_upwards [ha.duration_le,hi.prod_right_ae,H.difference hf hg,H.bound]
      with q ht hq hf' ha'
    have h₀ := jacobi_fiber hc hn ha' H.pos ht hq hf'.1
    rw [←hf'.2] at h₀
    refine (mul_le_mul_of_nonneg_left h₀ (E.bound q).1).trans ?_
    rw [tangentConstant,mul_assoc E.C]
    exact mul_le_mul_of_nonneg_right (E.bound q).2 ((sq_nonneg _).trans h₀)

theorem EndpointVariation.control (H : EndpointVariation E G J n u τ)
    (ha : FlightArea n b T u τ Q) (hc : 0 < c) (hn : ∀ x, c ≤ n.n x) :
    TangentialControl G := by
  let K := tangentConstant E T H.M c * circle.real univ * 3
  have hk : 0 ≤ K := mul_nonneg (mul_nonneg (mul_nonneg E.pos.le
    (mul_nonneg measureReal_nonneg (div_nonneg H.pos.le hc.le))) measureReal_nonneg)
      (by norm_num)
  refine ⟨Real.sqrt K + 1,by positivity,?_⟩
  intro i j U V hu hv
  obtain ⟨f,hf,hk',_,he⟩ := i.property
  obtain ⟨g,hg,hk'',_,he'⟩ := j.property
  have hi : TestSource f i.val := ⟨hf.of_le (by norm_cast),hk',he⟩
  have hj : TestSource g j.val := ⟨hg.of_le (by norm_cast),hk'',he'⟩
  have h := Real.le_sqrt_of_sq_le (H.energy ha hc hn hi hj (Helmholtz.P1S5Gain.graph_sub hu hv))
  rw [Real.sqrt_mul hk,Real.sqrt_sq (norm_nonneg _)] at h
  rw [dist_eq_norm,dist_eq_norm]
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

#print axioms EndpointVariation.energy
#print axioms EndpointVariation.control
end Helmholtz.Interfaces.RayForms
end
