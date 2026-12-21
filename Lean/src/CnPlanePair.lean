import CnCutCommutator

/-!
A direct Cauchy–Schwarz estimate on the same plane used for the cut
resolvent. Norm products are represented in the real L² space. No null
integral for a non-integrable function is used as a bound.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent


abbrev RealSpace := Lp ℝ 2 (volume : Measure Plane)

def modulus (u : Space) : RealSpace :=
  (Lp.memLp u).norm.toLp (fun x ↦ ‖u x‖)

theorem modulus_ae (u : Space) :
    ∀ᵐ x : Plane, modulus u x = ‖u x‖ :=
  (Lp.memLp u).norm.coeFn_toLp

theorem modulus_norm (u : Space) : ‖modulus u‖ = ‖u‖ := by
  have he : ‖modulus u‖^2 = ‖u‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [modulus_ae u] with x hx
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx,
      Real.norm_of_nonneg (norm_nonneg _)]
  nlinarith [norm_nonneg (modulus u),norm_nonneg u]

theorem plane_product (u v : Space) :
    Integrable (fun x ↦ ‖u x‖*‖v x‖) ∧ (∫ x, ‖u x‖*‖v x‖) ≤ ‖u‖*‖v‖ := by
  have he : (fun x ↦ inner ℝ (modulus u x) (modulus v x)) =ᵐ[volume]
      (fun x ↦ ‖u x‖*‖v x‖) := by
    filter_upwards [modulus_ae u,modulus_ae v] with x hx hy
    rw [hx,hy,Real.inner_apply,mul_comm]
  constructor
  · have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp
      (Lp.memLp u)
    have hj := (memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp
      (Lp.memLp v)
    apply (hi.add hj).mono' ((Lp.memLp u).aestronglyMeasurable.norm.mul
      (Lp.memLp v).aestronglyMeasurable.norm)
    filter_upwards with x
    simp only [Pi.mul_apply,Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖u x‖-‖v x‖),sq_nonneg ‖u x‖,sq_nonneg ‖v x‖]
  · rw [← integral_congr_ae he,← L2.inner_def]
    exact (real_inner_le_norm _ _).trans_eq (by rw [modulus_norm,modulus_norm])

theorem local_product {r : ℝ} {f : Field} (hf : Continuous f) (v : Space)
    (hz : ∀ x, r ≤ ‖x‖ → f x = 0) :
    Integrable (fun x ↦ ‖f x‖*‖v x‖) ∧ (∫ x, ‖f x‖*‖v x‖) ≤ diskNorm r f*‖v‖ := by
  obtain ⟨hi,hb⟩ := plane_product (onBall r f hf) v
  have he : (fun x ↦ ‖onBall r f hf x‖*‖v x‖) =ᵐ[volume] (fun x ↦ ‖f x‖*‖v x‖) := by
    filter_upwards [ball_ae r f hf] with x hx
    rw [hx]
    by_cases h : x ∈ ball r
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h,hz x (by rw [mem_ball] at h; linarith)]
  rw [disk_extension _ hf,← integral_congr_ae he]
  exact ⟨hi.congr he,hb⟩

#print axioms modulus_ae
#print axioms modulus_norm
#print axioms plane_product
#print axioms local_product

end Helmholtz.Direct.Comparison
end
