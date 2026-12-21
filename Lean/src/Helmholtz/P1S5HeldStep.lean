import Helmholtz.P1S5Dyadic
import Helmholtz.P1S5BoundsAt

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
After the polar displacement is fixed, two mean value estimates
control the pure second differences by the polar two-jet.
-/
noncomputable section
namespace Helmholtz.P1S5Window
open Helmholtz.Data Helmholtz.P1S5Kernel Helmholtz.P1S5Polar
set_option maxHeartbeats 1000000

variable {f : Plane → ℝ} {L : ℝ}

theorem smooth_small (hf : ∀ x, Bounded L f x) : Small f L := by
  refine ⟨fun x => (Real.norm_eq_abs _).symm.trans_le (hf x).value,?_⟩
  intro j x t ht
  exact (Real.norm_eq_abs _).symm.trans_le (mean_step (x:=x) (g:=f) ht j
    fun z _ => ⟨(hf z).1.differentiableAt (by simp),(hf z).first⟩)

theorem smooth_second (hf : ∀ x, Bounded L f x) : Second f L := by
  intro j x t ht
  have hd (z : Plane) := ((hf z).1.differentiableAt (by simp)).hasFDerivAt
  let g := fun z => jump f j z t
  have hg (z : Plane) : HasFDerivAt g
      (fderiv ℝ f (z+t • direction j)-fderiv ℝ f z) z := by
    exact ((hd (z+t • direction j)).comp z (f:=fun a => a+t • direction j)
      ((hasFDerivAt_id z).add_const _)).sub (hd z)
  rw [pow_two,← mul_assoc]
  refine (Real.norm_eq_abs _).symm.trans_le (mean_step (x:=x) (g:=g) ht j ?_)
  intro z _
  refine ⟨(hg z).differentiableAt,?_⟩
  rw [(hg z).fderiv]
  refine mean_step (x:=z) (g:=fderiv ℝ f) ht j ?_
  intro w _
  have h : ContDiffAt ℝ 1 (fderiv ℝ f) w := (hf w).1.fderiv_right (by norm_num)
  exact ⟨h.differentiableAt (by simp),(hf w).second⟩

#print axioms smooth_small
#print axioms smooth_second
end Helmholtz.P1S5Window
end
