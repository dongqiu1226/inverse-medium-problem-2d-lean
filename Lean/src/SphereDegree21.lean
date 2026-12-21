import ChartModel21
import HarmonicTail21
import WFC1FinishSphere

/-! Quantitative passage from rapidly decreasing matrix elements to
a graph error. The multiplicity of degree i on S² is exactly 2i+1. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {k : ℕ → ℝ}
set_option maxHeartbeats 2200000

theorem harmonic_mem (H : HarmonicBasis ν) (i : ℕ) (m : Fin (2*i+1)) :
    H.basis ⟨i,m⟩ ∈ H.chart.D i := by
  refine ⟨H.basis ⟨i,m⟩,?_⟩
  change degreePart H.basis i _ = _
  rw [degree_apply,Finset.sum_eq_single m]
  · rw [H.basis.repr_apply_apply,orthonormal_iff_ite.mp H.basis.orthonormal]
    simp
  · intro n _ hn
    rw [H.basis.repr_apply_apply,orthonormal_iff_ite.mp H.basis.orthonormal]
    simp [hn]
  simp

private theorem mode_weight {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    (2*i+1) / (1+j+i)^6 ≤ 2 * (1/(j+1)^3) * (1/(i+1)^2) := by
  have hp : 0 < 1+j+i := by positivity
  have h₁ : (i+1)^3 ≤ (1+j+i)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h₂ : (j+1)^3 ≤ (1+j+i)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hm := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  field_simp
  nlinarith only [hm,show 0 ≤ (i+1)^2*(j+1)^3 by positivity]

theorem degree_decay_of_smoothing (H : HarmonicBasis ν) (hk : ∀ n, 1 ≤ k n)
    {R : Family (Waves ν)} (hr : DiskClass.SmoothingError H.chart k R) :
    DegreeDecay H.chart k R := by
  let w := fun i : ℕ => 1 / ((i:ℝ)+1)^2
  have hw : Summable w := by
    convert! (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num) using 1
    funext i
    simp only [w,Real.rpow_two,sq_abs]
  intro r
  obtain ⟨C,hC⟩ := hr.2 6 r
  have hw' : 0 ≤ ∑' i, w i := tsum_nonneg (fun _ => by unfold w; positivity)
  refine ⟨2 * |C| * (∑' i, w i),by positivity,?_⟩
  intro n j x hx
  have hp : 0 < scale k n := inv_pos.mpr (zero_lt_one.trans_le (hk n))
  let B := |C| * scale k n ^ r * ‖x‖
  have hb : 0 ≤ B := by unfold B; positivity
  refine (HasSum.norm_le_of_bounded (degree_sum H.basis (R n x))
    (hw.hasSum.mul_left (B * (2 * (1/((j:ℝ)+1)^3)))) ?_).trans_eq ?_
  · intro i
    have he (m : Fin (2*i+1)) :
        ‖H.basis.repr (R n x) ⟨i,m⟩ • H.basis ⟨i,m⟩‖ ≤ B / (1+(j:ℝ)+i)^6 := by
      have h := hC n j i x hx _ (harmonic_mem H i m)
      rw [H.basis.orthonormal.norm_eq_one,mul_one] at h
      rw [norm_smul,H.basis.orthonormal.norm_eq_one,mul_one,H.basis.repr_apply_apply,
        norm_inner_symm,le_div_iff₀ (by positivity),mul_comm]
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (norm_nonneg _))
    rw [degree_apply]
    refine (norm_sum_le_of_le _ (fun m _ => he m)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    exact le_trans (le_of_eq (show (2*(i:ℝ)+1)*(B/(1+(j:ℝ)+i)^6) =
        B*((2*(i:ℝ)+1)/(1+(j:ℝ)+i)^6) by ring))
      ((mul_le_mul_of_nonneg_left (mode_weight (Nat.cast_nonneg i) (Nat.cast_nonneg j)) hb).trans_eq
        (by unfold w; ring))
  unfold B
  ring

#print axioms degree_decay_of_smoothing
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
