import P1S5Geometric
import Helmholtz.P1S5JacobiTest

/-!
Class C. Lemma 5.5, source/main.tex 1635–1678.
The change of variables z=y−x puts the area coefficient in the
correct order. Santaló then identifies the averaged function with
the adjoint applied to the transformed test.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Window Helmholtz.P1S5Gain Helmholtz.P1S5Polar
open Helmholtz.P1S5Symbol (fourth)
open MeasureTheory Set Metric
open scoped ContDiff
set_option maxHeartbeats 1300000

variable {A : Type*} [MetricSpace A] {s r c B : ℝ} {G : A → Coeffs}
    {n : Medium} {j : Kernel} {f : Plane → ℝ}

def OpticalIdentity (r : ℝ) (n : Medium) (j : Kernel) (g : Coeffs) : Prop :=
  ∀ x ∈ ball (0:Plane) r, ∀ y ∈ D, x ≠ y →
    j y x = radius (x,y) * g.D (coords (x,y)) * g.J (coords (x,y)) ∧
    (fourth n x)⁻¹ * (fourth n y)⁻¹ = g.W (coords (x,y))

omit [MetricSpace A] in
theorem fixed_shift (hs : 1 < s) (hr : r < s) {a : A}
    (hj : OpticalIdentity r n j (G a)) (ht : tsupport f ⊆ ball (0:Plane) r)
    {x y : Plane} (hy : y ∈ D) (hp : x ≠ y) :
    P1S5Gain.cap s (y-x) * fixedTest hs f G a (y-x) y = normal j y x * f x := by
  have hy' : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
  have hd : disk hs y = 1 :=
    (disk hs).one_of_mem_closedBall (by simpa [disk,mem_closedBall] using hy'.le)
  unfold fixedTest
  rw [Function.comp_apply,held_coords,sub_sub_cancel,inverseTest,amplitude,
    endpoint_coords _ (show (x,y).1 ≠ (x,y).2 from hp)]
  simp only [hd,mul_one,show (coords (x,y)).1 = x from rfl]
  by_cases hx : x ∈ ball (0:Plane) r
  · have hx' : ‖x‖ < r := mem_ball_zero_iff.mp hx
    rw [cap_same s (y-x) (by linarith [norm_sub_le y x]),normal,(hj _ hx _ hy hp).1]
    unfold radius
    dsimp
    ring
  have he : f x = 0 := by
    by_contra h
    exact hx (ht (subset_tsupport f h))
  simp [he]

theorem averaged_row (hs : 1 < s) (hr : r < s) {a : A}
    (hj : OpticalIdentity r n j (G a)) {i : Test r}
    (ht : tsupport f ⊆ ball (0:Plane) r) (he : ⇑i.val =ᵐ[volume] f)
    {L : ℝ} (hh : Held L (fixedTest hs f G)) {y : Plane} (hy : y ∈ D) :
    Integrable (fun x => normal j y x * i.val x) ∧
      familyAvg s (fixedTest hs f G) a y = ∫ x, normal j y x * i.val x := by
  let g := fun z => P1S5Gain.cap s z * fixedTest hs f G a z y
  have hi : Integrable g := hh.integrable s a y
  have h : (fun x => g (y-x)) =ᵐ[volume] fun x => normal j y x * i.val x := by
    have hn : ∀ᵐ x ∂(volume : Measure Plane), x ≠ y := by simp [ae_iff]
    filter_upwards [hn,he] with x hx hx'
    rw [hx']
    exact fixed_shift hs hr hj ht hy hx
  refine ⟨((volume.measurePreserving_sub_left y).integrable_comp_of_integrable hi).congr h,?_⟩
  exact (integral_sub_left_eq_self g volume y).symm.trans (integral_congr_ae h)

#print axioms fixed_shift
#print axioms averaged_row
end Helmholtz.Interfaces.RayForms
end
