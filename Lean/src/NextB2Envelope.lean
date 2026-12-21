import NextB2Young

/-! Lemma 5.5, inversion after the normal operator.
The cancellation of absolute frequencies buys one derivative away
from zero. At the origin the residual weight is the locally integrable
Riesz kernel. Four ordinary spatial derivatives leave power 5/2 in
the convolution variable, strictly above the dimension. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Riesz (localKernel local_nonneg local_int)
open Helmholtz.P1S5Symbol (Symbol)
open MeasureTheory FourierTransform Metric Set
open scoped Real
set_option maxHeartbeats 1400000

def κ : ℝ := 1+2*π
def reach (x : Plane) := 1+‖x‖
def root (x : Plane) := Real.sqrt (weight x)
def tail (x : Plane) := (1+‖x‖)^(-(5/2:ℝ))
def kernel (D : ℝ) (x : Plane) := κ^2*(1280*D)*tail x

theorem κ_le : 1 ≤ κ := le_add_of_nonneg_right (by positivity)
theorem κ_pos : 0 < κ := zero_lt_one.trans_le κ_le
theorem reach_pos (x : Plane) : 0 < reach x := by unfold reach;positivity
theorem root_pos (x : Plane) : 0 < root x := Real.sqrt_pos.mpr (weightE_pos _)
theorem root_sq (x : Plane) : root x ^ 2 = weight x :=
  Real.sq_sqrt (weightE_pos x).le

theorem weight_up (x : Plane) : weight x ≤ 1+2*π*‖x‖ := by
  rw [weight,Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [show 0 ≤ 2*π*‖x‖ by positivity]⟩

theorem root_shift (x z : Plane) :
    root x ≤ κ * Real.sqrt (reach (x-z)) * root z := by
  have hk := κ_pos
  have hr := reach_pos (x-z)
  have hw := weight_one z
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (root_pos z).le)
  rw [mul_pow,mul_pow,root_sq,root_sq,Real.sq_sqrt hr.le]
  have hg : 2*π*‖z‖ ≤ weight z := by
    simpa only [modulusE,Complex.norm_of_nonneg (by positivity : 0 ≤ 2*π*‖z‖)]
      using modulusE_bound z
  have hπ : 1 ≤ 2*π := by linarith [Real.pi_gt_three]
  calc
    _ ≤ 1+2*π*‖x‖ := weight_up x
    _ ≤ weight z+2*π*(‖x-z‖+weight z) :=
      add_le_add hw (mul_le_mul_of_nonneg_left
        (by linarith [norm_sub_norm_le x z,weight_large z]) (by positivity))
    _ ≤ κ * reach (x-z) * weight z := by
      unfold κ reach
      nlinarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*π*‖x-z‖ by positivity),
        mul_nonneg (norm_nonneg (x-z)) (weightE_pos z).le]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (weightE_pos z).le
      exact mul_le_mul_of_nonneg_right (by nlinarith [κ_le]) hr.le

theorem root_divide (z : Plane) :
    root z / ‖z‖ ≤ κ*((root z)⁻¹+localKernel z) := by
  have hk := κ_pos
  have hr := root_pos z
  rcases le_total ‖z‖ 1 with h|h
  · have hx : root z ≤ κ := by
      apply le_of_sq_le_sq _ hk.le
      rw [root_sq]
      refine (weight_up _).trans ?_
      unfold κ
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*π by positivity),
        sq_nonneg (2*π),Real.pi_pos]
    rw [localKernel,indicator_of_mem (show z ∈ closedBall (0:Plane) 2 by
      simpa [Metric.mem_closedBall] using h.trans (by norm_num : (1:ℝ) ≤ 2)),div_eq_mul_inv]
    exact mul_le_mul hx (le_add_of_nonneg_left (by positivity)) (by positivity) hk.le
  · have hz := zero_lt_one.trans_le h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (local_nonneg z)) hk.le)
    rw [← div_eq_mul_inv,div_le_div_iff₀ hz hr,← sq,root_sq]
    exact P1S5Gain.weight_upper z h

theorem tail_integrable : Integrable tail :=
  integrable_one_add_norm (by norm_num [Plane])

theorem tail_square : Integrable (fun x => tail x ^ 2) := by
  have he : (fun x => tail x ^ 2) = fun x => (1+‖x‖)^(-(5:ℝ)) := by
    funext x
    unfold tail
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [he]
  exact integrable_one_add_norm (by norm_num [Plane])

def cost (D : ℝ) := κ^2*(1280*D)*
  ((∫ x, tail x)+Real.sqrt (∫ x, tail x^2))

theorem kernel_bounds {D : ℝ} (hd : 0 ≤ D) :
    Total (kernel D) (cost D) ∧ Square (kernel D) (cost D) := by
  have hn (x : Plane) : 0 ≤ tail x := by unfold tail;positivity
  have hm : Measurable tail := by unfold tail;fun_prop
  have hi : 0 ≤ ∫ x, tail x := integral_nonneg (fun x => hn x)
  have hu : 0 ≤ ∫ x, tail x ^ 2 := integral_nonneg (fun x => sq_nonneg (tail x))
  have hs : Square tail (Real.sqrt (∫ x, tail x^2)) :=
    ⟨hn,hm,tail_square,Real.sqrt_nonneg _,(Real.sq_sqrt hu).symm.le⟩
  have hz : 0 ≤ κ^2*(1280*D) := by positivity
  refine ⟨⟨fun x => mul_nonneg hz (hn x),measurable_const.mul hm,
    tail_integrable.const_mul _,?_⟩,(hs.scale hz).enlarge ?_⟩
  · unfold kernel cost
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hz
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hi) hz

theorem shift_bound {p : SpectrumE} {D : ℝ} (hp : Symbol p D) (hd : 0 ≤ D) (x : Plane) :
    Real.sqrt (reach x) * reach x * ‖𝓕 p x‖ ≤ (1280*D)*tail x := by
  have hr := reach_pos x
  refine (mul_le_mul_of_nonneg_left (hp.decay hd x) (by positivity :
    0 ≤ Real.sqrt (reach x)*reach x)).trans_eq ?_
  change Real.sqrt (reach x)*reach x*(1280*D/reach x^4) =
    1280*D*reach x^(-(5/2:ℝ))
  rw [div_eq_mul_inv,Real.sqrt_eq_rpow,← Real.rpow_natCast,
    ← Real.rpow_neg hr.le]
  have he : reach x ^ ((1:ℝ)/2) * reach x * reach x ^ (-((4:ℕ):ℝ)) =
      reach x ^ (-(5/2:ℝ)) := by
    rw [← Real.rpow_add_one hr.ne',← Real.rpow_add hr]
    norm_num
  rw [← he]
  ring

theorem principal_bound {p : SpectrumE} {D : ℝ} (hp : Symbol p D) (hd : 0 ≤ D)
    (x z : Plane) :
    root x * ‖𝓕 p (x-z)‖ * ‖x-z‖ / ‖z‖ ≤
      kernel D (x-z) * ((root z)⁻¹ + localKernel z) := by
  have hk := κ_pos
  have hn := local_nonneg z
  have hr := root_pos z
  have hx := root_pos x
  have ht := reach_pos (x-z)
  calc
    _ ≤ κ*Real.sqrt (reach (x-z))*root z * ‖𝓕 p (x-z)‖ * reach (x-z) / ‖z‖ := by
      gcongr
      · exact root_shift x z
      · exact le_add_of_nonneg_left zero_le_one
    _ = κ * (Real.sqrt (reach (x-z))*reach (x-z)*‖𝓕 p (x-z)‖)*(root z/‖z‖) := by ring
    _ ≤ κ * (1280*D*tail (x-z))*(κ*((root z)⁻¹ + localKernel z)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (shift_bound hp hd _) hk.le)
        (root_divide z) (by positivity) (mul_nonneg hk.le
        (mul_nonneg (by positivity) (by unfold tail;positivity)))
    _ = _ := by unfold kernel; ring

end Helmholtz.Simple.Upper.HalfOrder
end
