import WFC3Average
import WFC0Moment

/-! An H^(5/2) realization on actual media. The total extension by zero
is never used for smooth media, even without the half-disk support bound. -/
noncomputable section
open MeasureTheory Helmholtz.Data Filter Helmholtz.Critical.WFC0
open scoped FourierTransform Real Topology SchwartzMap ContDiff
namespace Helmholtz.Instability.Strip

def coeff (n : Medium) (z : Plane) : ℂ := ((n.n z - 1 : ℝ) : ℂ)

open Classical in
def contrast (n : Medium) : HSpace :=
  if h : ∃ u, h52rep (coeff n) u then Classical.choose h else 0

theorem h52rep_unique {f : Plane → ℂ} {u v : HSpace} (hu : h52rep f u) (hv : h52rep f v) :
    u = v := by
  apply Lp.ext
  exact EventuallyEq.trans hu (EventuallyEq.symm hv)

theorem contrast_eq {n : Medium} {u : HSpace} (hu : h52rep (coeff n) u) :
    contrast n = u := by
  have h : ∃ u, h52rep (coeff n) u := ⟨u,hu⟩
  rw [contrast,dif_pos h]
  exact h52rep_unique (Classical.choose_spec h) hu

theorem contrast_free {n : Medium} (h : ∀ z, n.n z = 1) : contrast n = 0 := by
  apply contrast_eq
  have he : coeff n = 0 := funext fun z => by simp [coeff,h]
  have hw : weighted 0 = 0 := by simpa using weighted_smul (0 : Plane → ℂ) 0
  rw [h52rep,he,hw]
  exact Lp.coeFn_zero ℂ 2 volume

theorem coeff_support (n : Medium) : HasCompactSupport (coeff n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Plane) 1)
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! h
  exact hz (by simp [coeff,n.exterior z h.le])

theorem smooth_h52 {f : Plane → ℂ} (hs : HasCompactSupport f) (hc : ContDiff ℝ ∞ f) :
    ∃ u : HSpace, h52rep f u := by
  let g := hs.toSchwartzMap hc
  let G : 𝓢(Plane,ℂ) := 𝓕 g
  let C := (1+2*π)^5 * 2^5
  have hC : 0 ≤ C := by unfold C; positivity
  have hi := ((square_integrable G).add (moment_integrable G 5)).const_mul C
  have hm : MemLp (weighted f) 2 volume := by
    refine weighted_mem g.integrable hi (fun ξ => ?_)
    have h : (1+‖ξ‖)^5 ≤ 2^5 * (1+‖ξ‖^5) := by
      rcases le_total ‖ξ‖ 1 with hl|hl
      · refine (pow_le_pow_left₀ (by positivity) (show 1+‖ξ‖ ≤ 2 by linarith) 5).trans ?_
        exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
      · refine (pow_le_pow_left₀ (by positivity) (show 1+‖ξ‖ ≤ 2*‖ξ‖ by linarith) 5).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hw : h52Weight ξ ^ 2 ≤ C * (1+‖ξ‖^5) := by
      unfold C
      rw [mul_assoc]
      exact (h52Weight_sq ξ).trans (mul_le_mul_of_nonneg_left h (by positivity))
    change ‖weighted f ξ‖ * ‖weighted f ξ‖ ≤ C * (‖𝓕 f ξ‖^2 + ‖ξ‖^5 * ‖𝓕 f ξ‖^2)
    rw [← sq,weighted_norm,mul_pow]
    exact (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans_eq (by ring)
  exact ⟨hm.toLp _,hm.coeFn_toLp⟩

theorem contrast_spec {n : Medium} (h : ContDiff ℝ ∞ n.n) :
    h52rep (coeff n) (contrast n) := by
  have hc : ContDiff ℝ ∞ (coeff n) := Complex.ofRealCLM.contDiff.comp (h.sub contDiff_const)
  obtain ⟨u,hu⟩ := smooth_h52 (coeff_support n) hc
  rw [contrast_eq hu]
  exact hu

theorem h52rep_add {f g : Plane → ℂ} {u v : HSpace}
    (hf : Integrable f) (hg : Integrable g) (hu : h52rep f u) (hv : h52rep g v) :
    h52rep (f+g) (u+v) := by
  rw [h52rep,weighted_add hf hg]
  filter_upwards [Lp.coeFn_add u v,hu,hv] with ξ he h₁ h₂
  rw [he,Pi.add_apply,Pi.add_apply,h₁,h₂]

#print axioms h52rep_unique
#print axioms contrast_eq
#print axioms contrast_free
#print axioms coeff_support
#print axioms smooth_h52
#print axioms contrast_spec
#print axioms h52rep_add
end Helmholtz.Instability.Strip
end
