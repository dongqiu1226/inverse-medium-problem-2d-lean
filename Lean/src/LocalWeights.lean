import JetCompactness

/- Section 2. Nonnegative kernels of mass one with bounded support.
Compact smooth choices are constructed below. Only the first three
properties enter the basic averaging inequalities. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

structure LocalWeight (w : Plane → ℝ) (r : ℝ) : Prop where
  cont : Continuous w
  nn : ∀ x, 0 ≤ w x
  supp : tsupport w ⊆ closedBall (0:Plane) r
  mass : (∫ z : Plane, w z) = 1

variable {w : Plane → ℝ} {r : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def average (w : Plane → ℝ) (f : Plane → E) := ∫ z : Plane, w z • f z

theorem LocalWeight.compact (h : LocalWeight w r) : HasCompactSupport w :=
  (isCompact_closedBall (0:Plane) r).of_isClosed_subset (isClosed_tsupport _) h.supp

theorem LocalWeight.radius (h : LocalWeight w r) {z : Plane} (hz : w z ≠ 0) :
    ‖z‖ ≤ r := by
  have hh := h.supp (subset_closure (show z ∈ Function.support w from hz))
  rwa [mem_closedBall,dist_zero_right] at hh

theorem LocalWeight.integrable (h : LocalWeight w r) :
    Integrable w volume := h.cont.integrable_of_hasCompactSupport h.compact

theorem LocalWeight.smul_int (h : LocalWeight w r) {f : Plane → E} (hf : Continuous f) :
    Integrable (fun z => w z • f z) volume := by
  apply (h.cont.smul hf).integrable_of_hasCompactSupport
  apply (isCompact_closedBall (0:Plane) r).of_isClosed_subset (isClosed_tsupport _)
  refine Set.Subset.trans (closure_mono ?_) h.supp
  intro z hz
  change w z • f z ≠ 0 at hz
  exact fun he => hz (by rw [show w z = 0 from he,zero_smul])

theorem LocalWeight.constant (h : LocalWeight w r) (u : E) :
    average w (fun _ => u) = u := by
  rw [average,integral_smul_const,h.mass,one_smul]

theorem LocalWeight.sub (h : LocalWeight w r) {f g : Plane → E}
    (hf : Continuous f) (hg : Continuous g) :
    average w f - average w g = average w (fun z => f z - g z) := by
  unfold average
  simp_rw [smul_sub]
  exact (integral_sub (h.smul_int hf) (h.smul_int hg)).symm

theorem LocalWeight.sub_const (h : LocalWeight w r) {f : Plane → E}
    (hf : Continuous f) (c : E) :
    average w f - c = average w (fun z => f z - c) := by
  simpa only [h.constant] using h.sub hf (show Continuous (fun _ : Plane => c) from continuous_const)

theorem LocalWeight.le (h : LocalWeight w r) {f g : Plane → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ z, ‖z‖ ≤ r → f z ≤ g z) :
    average w f ≤ average w g := by
  apply integral_mono (h.smul_int hf) (h.smul_int hg)
  intro z
  by_cases hz : w z = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (hfg z (h.radius hz)) (h.nn z)

theorem LocalWeight.norm_bound (h : LocalWeight w r) {f : Plane → E} {B : ℝ}
    (hf : Continuous f) (hb : ∀ z, ‖z‖ ≤ r → ‖f z‖ ≤ B) :
    ‖average w f‖ ≤ B := by
  have hi := h.le hf.norm (show Continuous (fun _ : Plane => B) from continuous_const) hb
  rw [h.constant] at hi
  apply (norm_integral_le_integral_norm _).trans
  have hw (z : Plane) : ‖w z‖ = w z := by rw [Real.norm_eq_abs,abs_of_nonneg (h.nn z)]
  simpa only [average,norm_smul,hw,smul_eq_mul] using hi

theorem average_apply (h : LocalWeight w r) {F : Plane → (Plane →L[ℝ] ℝ)}
    (hf : Continuous F) (v : Plane) :
    average w F v = average w (fun z => F z v) := by
  rw [average,ContinuousLinearMap.integral_apply (h.smul_int hf)]
  simp only [ContinuousLinearMap.smul_apply,average]

#print axioms LocalWeight.compact
#print axioms LocalWeight.radius
#print axioms LocalWeight.integrable
#print axioms LocalWeight.smul_int
#print axioms LocalWeight.constant
#print axioms LocalWeight.sub
#print axioms LocalWeight.sub_const
#print axioms LocalWeight.le
#print axioms LocalWeight.norm_bound
#print axioms average_apply
end Helmholtz.Concentration.Virial
end
