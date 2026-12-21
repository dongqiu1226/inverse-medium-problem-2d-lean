import Helmholtz.P1S5Derivative
import Helmholtz.P1RayGraph

/-!
Class C. Lemma 5.5, source/main.tex 1659–1663.
The H¹ duality estimate follows by summing the two directional Fourier
moments and applying Plancherel with the real inner product.
-/
noncomputable section
namespace Helmholtz.P1S5Kernel
open Helmholtz.Interfaces Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Filter FourierTransform
set_option maxHeartbeats 1200000

theorem moment_eq (f : Contrast) (j : Fin 2) (ξ : Plane) :
    ‖partialWave f j ξ‖^2 = (2*Real.pi*ξ j)^2 * ‖freq f ξ‖^2 := by
  rw [partialWave,norm_mul,mul_pow,factor,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem graph_eq (f : Contrast) (ξ : Plane) :
    (weight ξ)^2 * ‖freq f ξ‖^2 = ‖freq f ξ‖^2 + ‖partialWave f 0 ξ‖^2 +
      ‖partialWave f 1 ξ‖^2 := by
  have hs : (ξ 0)^2 + (ξ 1)^2 = ‖ξ‖^2 := by
    simpa only [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,pow_two] using
      real_inner_self_eq_norm_sq ξ
  rw [weight,Real.sq_sqrt (by positivity),mul_pow _ ‖ξ‖,← hs,moment_eq,moment_eq]
  ring

theorem derivative_graph {f : Contrast} {B : ℝ} (hf : Integrable (⇑f) volume)
    (hb : ‖f‖ ≤ B) (hd : Difference f B) :
    ∃ g : State, HOneCoordinate f g ∧ ‖g‖ ≤ 2*B := by
  obtain ⟨hi,h⟩ := moment hf hd 0
  obtain ⟨hj,h'⟩ := moment hf hd 1
  have hk := (Lp.memLp (freq f)).norm.integrable_sq
  have hmem : InHOne f := by
    unfold InHOne
    simp_rw [graph_eq]
    exact (hk.add hi).add hj
  obtain ⟨g,hg⟩ := hOne_coordinate_exists hmem
  refine ⟨g,hg,?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) ((norm_nonneg _).trans hb))
  have he : ‖g‖^2 = ∫ ξ, (weight ξ)^2 * ‖freq f ξ‖^2 := by
    rw [energy]
    apply integral_congr_ae
    filter_upwards [hg] with ξ hx
    rw [hx,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  simp_rw [graph_eq] at he
  have hk' : Integrable (fun ξ => ‖freq f ξ‖^2 + ‖partialWave f 0 ξ‖^2) := hk.add hi
  rw [he,integral_add hk' hj,integral_add hk hi,← energy,freq_norm]
  nlinarith only [h,h',sq_nonneg B,pow_le_pow_left₀ (norm_nonneg _) hb 2]

theorem freq_pair (v f : Contrast) :
    inner ℝ (freq v) (freq f) = inner ℝ v f := by
  have h := congrArg (fun t : ℝ => t^2) (freq_dist v f)
  simp only [dist_eq_norm,norm_sub_sq_real,freq_norm] at h
  linarith

theorem graph_pair {f : Contrast} {g : State} (hg : HOneCoordinate f g) (v : Contrast) :
    inner ℝ v f = inner ℝ (down v) g := by
  rw [← freq_pair,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [down_ae v,hg] with ξ hv hx
  have hp : weight ξ ≠ 0 := (zero_lt_one.trans_le (weight_one ξ)).ne'
  rw [hv,divide,hx,real_inner_smul_left,real_inner_smul_right,inv_mul_cancel_left₀ hp]

theorem dual {f : Contrast} {B : ℝ} (hf : Integrable (⇑f) volume)
    (hb : ‖f‖ ≤ B) (hd : Difference f B) (v : Contrast) :
    |inner ℝ v f| ≤ ‖down v‖ * (2*B) := by
  obtain ⟨g,hg,hh⟩ := derivative_graph hf hb hd
  rw [graph_pair hg]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))

#print axioms moment_eq
#print axioms graph_eq
#print axioms derivative_graph
#print axioms freq_pair
#print axioms graph_pair
#print axioms dual
end Helmholtz.P1S5Kernel
end
