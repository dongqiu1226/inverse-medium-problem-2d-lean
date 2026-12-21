import ScSmoothFamily
import CnPlanePair
import HourAAuxiliary

/-! The H^(5/2) weight in cycles per unit length. For a < 1/2
the loss of 1+a derivatives leaves the square of a Fourier majorant
integrable in dimension two. This is exactly where the strict gap
from the endpoint is needed. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.SobolevJet
open Set Filter MeasureTheory
open Helmholtz.Direct.Comparison (plane_product)
open Helmholtz.Nontrapping.EscapeGraph
open scoped Topology Real ContDiff

variable {a M : ℝ} {n : ScalarField}

theorem one_le (ξ : Plane) : 1 ≤ bracket ξ := by
  unfold bracket
  simpa only [Real.sqrt_one] using
    Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+‖scaled 1 ξ‖^2 from le_add_of_nonneg_right (sq_nonneg _))

theorem positive (ξ : Plane) : 0 < bracket ξ := zero_lt_one.trans_le (one_le ξ)

theorem bracket_cont : Continuous bracket := by unfold bracket scaled; fun_prop

def residual (a : ℝ) (ξ : Plane) : ℂ := (bracket ξ ^ (a-3/2) : ℝ)

theorem residual_norm (a : ℝ) (ξ : Plane) : ‖residual a ξ‖ = bracket ξ ^ (a-3/2) := by
  rw [residual,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (positive ξ).le _)]

theorem residual_sq (ha : a < 1/2) (ξ : Plane) :
    ‖residual a ξ‖^2 ≤ (2:ℝ)^(3-2*a) * (1+‖ξ‖)^(-(3-2*a)) := by
  have h : ‖ξ‖ ≤ ‖scaled 1 ξ‖ := by
    rw [scaled,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
  have h₁ : (1+‖ξ‖)/2 ≤ bracket ξ := by
    linarith [one_le ξ,bracket_dominates ξ]
  rw [residual_norm,← Real.rpow_mul_natCast (positive ξ).le,
    show (a-3/2)*(↑(2:ℕ):ℝ) = -(3-2*a) by norm_num <;> ring]
  apply (Real.rpow_le_rpow_of_nonpos (by positivity) h₁ (by linarith :
    -(3-2*a) ≤ 0)).trans_eq
  rw [Real.div_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity :
    (0:ℝ) ≤ 2),div_inv_eq_mul,mul_comm]

theorem residual_mem (ha : a < 1/2) : MemLp (residual a) 2 volume := by
  have hc : Continuous (residual a) :=
    Complex.continuous_ofReal.comp (bracket_cont.rpow_const (fun ξ => Or.inl (positive ξ).ne'))
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  have ht : Integrable (fun ξ : Plane => (1+‖ξ‖)^(-(3-2*a))) :=
    integrable_one_add_norm (by norm_num [Plane]; linarith)
  have hi := ht.const_mul ((2:ℝ)^(3-2*a))
  refine hi.mono' (hc.norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact residual_sq ha ξ

/-- One integrable scalar majorant for the function, its first
differential, and the Hölder quotient of that differential. -/
structure Majorant (a : ℝ) (g : Signal) (b : Plane → ℝ) : Prop where
  integrable : Integrable b
  bound : ∀ᵐ ξ : Plane, bracket ξ ^ (1+a) * ‖g ξ‖ ≤ b ξ

theorem majorant (ha : a < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ScalarField} {M : ℝ}, Sobolev52 n M →
      ∃ (u : Signal) (b : Plane → ℝ), (fun x => u x) =ᵐ[volume] profile n ∧
        Majorant a (physicalFrame u) b ∧ (∫ ξ, b ξ) ≤ C*M := by
  let v : Signal := (residual_mem ha).toLp _
  have hv : (v : Plane → ℂ) =ᵐ[volume] residual a := (residual_mem ha).coeFn_toLp
  refine ⟨‖v‖,norm_nonneg _,?_⟩
  rintro n M ⟨u,w,hu,hw,hm⟩
  obtain ⟨hi,hc⟩ := plane_product v w
  refine ⟨u,fun ξ => ‖v ξ‖*‖w ξ‖,hu,⟨hi,?_⟩,
    hc.trans (mul_le_mul_of_nonneg_left hm (norm_nonneg _))⟩
  filter_upwards [hv,hw] with ξ hv hw
  rw [hv,hw,residual_norm,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (positive ξ).le _),← mul_assoc,
    ← Real.rpow_add (positive ξ),show a-3/2+5/2 = 1+a by ring]

theorem dominates_value (ha : 0 < a) (ξ : Plane) (z : ℂ) :
    ‖z‖ ≤ bracket ξ ^ (1+a) * ‖z‖ :=
  le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow (one_le ξ) (by positivity))

theorem dominates_slope (ha : 0 < a) (ξ : Plane) (z : ℂ) :
    ‖scaled 1 ξ‖ * ‖z‖ ≤ bracket ξ ^ (1+a) * ‖z‖ := by
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (bracket_dominates ξ).trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (one_le ξ) (show (1:ℝ) ≤ 1+a by linarith))

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.SobolevJet
end
