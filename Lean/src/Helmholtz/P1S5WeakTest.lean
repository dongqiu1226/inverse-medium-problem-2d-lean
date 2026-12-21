import Helmholtz.P1S5Centered
import Helmholtz.P1S5WeightedDensity
import Helmholtz.P1S5Disk
import Helmholtz.P1RayGraph

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
Extend the weak normal equation from smooth real tests to all L²
tests supported in the enlarged disk. The two factors in the
homogeneous Riesz form belong to the same Fourier space.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable {n : Medium} {r : ℝ} {u : ℕ → State} {U F : State}
    {w : ℕ → Contrast} {v : Contrast}

theorem spectral_converges (hw : ∀ i, Inside r (w i)) (hu : ∀ i, Spectral (w i) (u i))
    (hv : Inside r v) (hU : Spectral v U) (ht : Tendsto w atTop (𝓝 v)) :
    Tendsto u atTop (𝓝 U) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc := (tendsto_iff_dist_tendsto_zero.mp ht).const_mul (diskCost r)
  rw [mul_zero] at hc
  refine squeeze_zero (fun _ => dist_nonneg) ?_ hc
  intro i
  rw [dist_eq_norm,dist_eq_norm]
  exact ((hw i).sub hv).spectral_bound ((hu i).sub hU)

theorem weak_extend (h : ∀ (i : Test r) (w : Contrast) (W : State),
    Scaled n i.val w → Spectral w W → inner ℝ U W = inner ℝ F (freq w))
    (v : Contrast) (V : State) (hv : Inside r v) (hV : Spectral v V) :
    inner ℝ U V = inner ℝ F (freq v) := by
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp (weighted_density n hv)
  have hs (i : ℕ) := weighted_inside (hx i)
  choose y hy using fun i => spectral_exists (hs i).riesz_int
  have hc := spectral_converges hs hy hv hV ht
  have hf : Tendsto (fun i => freq (x i)) atTop (𝓝 (freq v)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp_rw [freq_dist]
    exact tendsto_iff_dist_tendsto_zero.mp ht
  have he (i : ℕ) : inner ℝ U (y i) = inner ℝ F (freq (x i)) := by
    obtain ⟨t,ht'⟩ := weighted_test (hx i)
    exact h t _ _ ht' (hy i)
  exact tendsto_nhds_unique ((tendsto_const_nhds.inner hc).congr he)
    (tendsto_const_nhds.inner hf)

theorem zero_power (F : State) : Integrable (power 0 F) := by
  unfold power
  simpa only [pow_zero,one_mul] using (Lp.memLp F).norm.integrable_sq

theorem weak_gain {k : ℕ} (hk : k = 0 ∨ k = 2) (hr : 1 < r)
    (hw : ∀ i, Supported (w i)) (hu : ∀ i, Spectral (w i) (u i))
    (ht : Tendsto u atTop (𝓝 U)) (hf : Integrable (power (k+2) F))
    (h : ∀ (i : Test r) (w : Contrast) (W : State),
      Scaled n i.val w → Spectral w W → inner ℝ U W = inner ℝ F (freq w)) :
    Integrable (power (k+1) U) := by
  have hi := power_density (Lp.stronglyMeasurable F).measurable (zero_power F) hf
  obtain ⟨H,hH⟩ := raised_exists hi.integrable
  exact localized_gain hk hr hw hu ht hf hH (weak_extend h)

#print axioms spectral_converges
#print axioms weak_extend
#print axioms zero_power
#print axioms weak_gain
end Helmholtz.P1S5Gain
end
