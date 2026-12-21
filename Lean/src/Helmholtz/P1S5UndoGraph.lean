import Helmholtz.P1S5MetricSlope

/-!
Class C. Lemma 5.5, source/main.tex 1672–1678.
Pass the first derivative through multiplication by n^(1/4), and
recover the original graph norm of an unweighted contrast.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel MeasureTheory Filter Real
set_option maxHeartbeats 1200000

variable {n : Medium} {v w h : Contrast} {U : State} {B : ℝ}

theorem pair_bound (hp : ∀ᵐ x ∂volume, |v x| ≤ B * |w x| + B * |h x|) :
    ‖v‖^2 ≤ 2*B^2*(‖w‖^2+‖h‖^2) := by
  rw [real_energy,real_energy,real_energy]
  have hi : Integrable (fun x => w x ^ 2 + h x ^ 2) := (real_int w).add (real_int h)
  rw [← integral_add (real_int w) (real_int h),← integral_const_mul]
  refine integral_mono_ae (real_int v) (hi.const_mul _) ?_
  filter_upwards [hp] with x hx
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h₂ := sq_nonneg (B * |w x| - B * |h x|)
  rw [sq_abs] at h₁
  have he : (B * |w x| + B * |h x|)^2 + (B * |w x| - B * |h x|)^2 =
      2*B^2*(w x ^ 2+h x ^ 2) := by
    rw [← sq_abs (w x),← sq_abs (h x)]
    ring
  linarith only [h₁,h₂,he]

theorem inverse_difference (hn : ContDiff ℝ 4 n.n) (hv : Supported v)
    (hw : Scaled n v w) (hi : Integrable (power 2 (freq w))) :
    ∃ K : ℝ, ‖v‖ ≤ K ∧ Difference v K := by
  obtain ⟨D,_,hD⟩ := slope_pointwise hn hv hw
  let A := √((2*π)^2 * ∫ ξ, power 2 (freq w) ξ)
  let K := √(2*D^2*(A^2+‖w‖^2))
  refine ⟨‖v‖ + K,le_add_of_nonneg_right (sqrt_nonneg _),?_⟩
  intro j t ht ht'
  refine ⟨_,slope_int j hv t,?_,slope_ae j v t⟩
  refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
  have h := slope_small j (hw.support hv) hi ht
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt (by positivity)]
  exact (pair_bound (hD j t ht ht')).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) h 2) _)
      (by positivity))

theorem inverse_one (hn : ContDiff ℝ 4 n.n) (hv : Supported v)
    (hw : Scaled n v w) (hu : Spectral w U) (hi : Integrable (power 3 U)) : InHOne v := by
  obtain ⟨_,hb,hd⟩ := inverse_difference hn hv hw (spectral_power hu hi)
  obtain ⟨g,hg,_⟩ := derivative_graph (show Inside 1 v from hv).integrable hb hd
  apply ((Lp.memLp g).norm.integrable_sq).congr
  filter_upwards [hg] with ξ hx
  rw [hx,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

#print axioms pair_bound
#print axioms inverse_difference
#print axioms inverse_one
end Helmholtz.P1S5Gain
end
