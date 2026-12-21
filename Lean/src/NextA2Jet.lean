import NextA2Prepare
import HourDClosed

/-! Signed regularization on the full plane. The first derivative also
obeys the same signed average formula, including at radius zero.
Neither the estimates nor the choice of radius require a density for μ. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
  (mollify FirstBound HolderGrad average_error)
open Helmholtz.Paper.SmoothFamily
  (signedAverage shifted mollify_signed signed_smooth signed_derivative scale_radius)
open Helmholtz.Paper.SmoothRows (smoothAt rho)
open Helmholtz.Concentration.Virial (C1Close)
open scoped ContDiff Topology

variable {μ : Measure Plane} [IsProbabilityMeasure μ] {r D A α h δ : ℝ}
  {m : Plane → ℝ}

section average
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem signed_estimate {a b c d z : F} {e : ℝ}
    (ha : ‖a-z‖ ≤ e) (hb : ‖b-z‖ ≤ e) (hc : ‖c-z‖ ≤ e) (hd : ‖d-z‖ ≤ e) :
    ‖(2/3:ℝ) • (a+b) - (1/6:ℝ) • (c+d) - z‖ ≤ 2*e := by
  have he : 0 ≤ e := (norm_nonneg _).trans ha
  rw [show (2/3:ℝ) • (a+b) - (1/6:ℝ) • (c+d) - z =
    (2/3:ℝ) • ((a-z)+(b-z)) - (1/6:ℝ) • ((c-z)+(d-z)) by module]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3),
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/6)]
  linarith [norm_add_le (a-z) (b-z),norm_add_le (c-z) (d-z)]

theorem signed_local (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hr : 0 ≤ r)
    {f : Plane → F} (hf : Continuous f) (x : Plane) {z : F} {e : ℝ}
    (hb : ∀ y, ‖y-x‖ ≤ r → ‖f y-z‖ ≤ e) :
    ‖signedAverage μ r f x - z‖ ≤ 2*e := by
  have hs (t : ℝ) (ht : |t| ≤ r) : ‖Helmholtz.Paper.SmoothFamily.shifted μ t f x-z‖ ≤ e := by
    have hc : Continuous (fun y : Plane => f (x+t • y)) :=
      by fun_prop
    apply (average_error hc.aestronglyMeasurable (μ:=μ) (x:=z) (B:=e) ?_).2
    filter_upwards [hμ] with y hy
    apply hb
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans ht
  exact signed_estimate (hs (r/2) (by rw [abs_of_nonneg (show 0 ≤ r/2 by positivity)]; linarith))
    (hs (-(r/2)) (by rw [abs_neg,abs_of_nonneg (show 0 ≤ r/2 by positivity)]; linarith))
    (hs r (abs_of_nonneg hr).le) (hs (-r) (by rw [abs_neg,abs_of_nonneg hr]))

theorem signed_bound (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hr : 0 ≤ r)
    {f : Plane → F} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ D) (x : Plane) :
    ‖signedAverage μ r f x‖ ≤ 2*D := by
  simpa only [sub_zero] using signed_local hμ hr hf x (z:=(0:F)) (e:=D)
    (fun y _ => by rw [sub_zero]; exact hb y)
end average

theorem raw_lipschitz (hm : FirstBound m D) (x y : Plane) :
    |m y-m x| ≤ D*‖x-y‖ := by
  rw [← Real.norm_eq_abs,norm_sub_rev x y]
  exact (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ => hm.cd.differentiable one_ne_zero _) (fun _ _ => hm.grad _)
    (mem_univ x) (mem_univ y)

theorem signed_first (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hm : FirstBound m D) (hr : 0 ≤ r) :
    FirstBound (mollify μ r m) (2*D) := by
  refine ⟨signed_smooth hm μ r,?_,?_⟩
  · intro x
    rw [mollify_signed hm,← Real.norm_eq_abs]
    exact signed_bound hμ hr hm.cd.continuous (fun y => by
      rw [Real.norm_eq_abs]; exact hm.bound y) x
  intro x
  rw [signed_derivative hm]
  exact signed_bound hμ hr (hm.cd.continuous_fderiv one_ne_zero) hm.grad x

theorem signed_value (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hm : FirstBound m D) (hr : 0 ≤ r)
    (x : Plane) : |mollify μ r m x-m x| ≤ 2*(D*r) := by
  rw [mollify_signed hm,← Real.norm_eq_abs]
  apply signed_local hμ hr hm.cd.continuous x
  intro y hy
  have hd : 0 ≤ D := (abs_nonneg _).trans (hm.bound x)
  rw [Real.norm_eq_abs]
  refine (raw_lipschitz hm x y).trans (mul_le_mul_of_nonneg_left ?_ hd)
  rwa [norm_sub_rev]

theorem signed_grad (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hm : FirstBound m D)
    (hg : HolderGrad m A α) (ha : 0 ≤ A) (hα : 0 ≤ α) (hr : 0 ≤ r)
    (x : Plane) : ‖fderiv ℝ (mollify μ r m) x-fderiv ℝ m x‖ ≤ 2*(A*r^α) := by
  rw [signed_derivative hm]
  apply signed_local hμ hr (hm.cd.continuous_fderiv one_ne_zero) x
  intro y hy
  exact (hg y x).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) hy hα) ha)

theorem signed_close (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hd : 0 ≤ D)
    (ha : 0 ≤ A) (hα : 0 < α) (hδ : 0 < δ) :
    ∃ H : ℝ, 0 < H ∧ ∀ h, 0 < h → h ≤ H →
      ∀ m : Plane → ℝ, FirstBound m D → HolderGrad m A α → C1Close (smoothAt μ m h) m δ := by
  let t := δ/(2*(D+A+1))
  have ht : 0 < t := by unfold t; positivity
  let q := min t (t^(1/α))
  have hq : 0 < q := by unfold q; positivity
  refine ⟨q^(1/rho),by positivity,?_⟩
  intro h hh hs m hm hg x
  obtain ⟨hr,h₁⟩ := scale_radius hq hh hs
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp h₁
  have ht' : 2*(D+A+1)*t = δ := by
    unfold t
    rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)*(D+A+1) ≠ 0)]
  have hp := Real.rpow_le_rpow hr h₃ hα.le
  rw [← Real.rpow_mul ht.le,one_div,inv_mul_cancel₀ hα.ne',Real.rpow_one] at hp
  refine ⟨(signed_value hμ hm hr x).trans ?_,(signed_grad hμ hm hg ha hα.le hr x).trans ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left h₂ hd,mul_nonneg ha ht.le]
  nlinarith [mul_le_mul_of_nonneg_left hp ha,mul_nonneg hd ht.le]

end Helmholtz.Nontrapping.ShellGain.Arc
end
