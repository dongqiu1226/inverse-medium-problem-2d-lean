import P1S5InteriorRows
import Helmholtz.P1S5Pair

/-!
Class C. Lemma 5.5, source/main.tex 1635–1643, 1667–1678.
Polar integration on the enlarged disk yields the physical normal
pairing. The row need not be estimated when the first sample is zero.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel MeasureTheory Set Metric Filter
set_option maxHeartbeats 1100000

variable {n : Medium} {r b : ℝ} {u : Rays} {τ : ExitTimes}
    {J : Medium → Contrast → InData b} {Q : Entry} {P : Center} {j : Kernel}

theorem interior_normal {S : Set Medium} (hn : n ∈ S)
    (hrep : RayRepresentation S b u τ J) (ht : TestRays r n b u τ J)
    (hq : PullbackNull b Q) (hp : Through n τ Q P) (hs : Santalo n b u τ Q)
    (hl : InteriorPolar r n u τ Q P j) (hm : Measurable (Function.uncurry j))
    {v : Contrast} (hv : Supported v) (i : Test r)
    (hi : Integrable (mixed (Function.swap (normal j)) i.val v) (volume.prod volume)) :
    inner ℝ (J n v) (J n i.val) =
      ∫ p, mixed (Function.swap (normal j)) i.val v p ∂(volume.prod volume) := by
  have he : (fun x : Plane => ∫ y, mixed (Function.swap (normal j)) i.val v (y,x)) =
      fun x => v x * ∫ y, normal j x y * i.val y := by
    funext x
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [mixed,Function.swap]
    ring
  have hd : (∫ x, v x * (∫ y, normal j x y * i.val y) ∂area) =
      ∫ x, v x * ∫ y, normal j x y * i.val y := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hv] with x hx
    intro h
    have hu : 1 ≤ ‖x‖ := by simpa [D,mem_ball] using h
    rw [hx hu,zero_mul]
  rw [adjoint_ray hn hrep hs hv,integral_prod_symm _ hi,he,← hd]
  apply integral_congr_ae
  filter_upwards [test_rows ht hq hp hl hm i,ae_restrict_of_ae hi.prod_left_ae] with x hx hy
  by_cases hz : v x = 0
  · rw [hz,zero_mul,zero_mul]
  congr 1
  apply hx
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hz) _).mp
  apply hy.congr
  filter_upwards with y
  simp only [mixed,Function.swap]
  ring

#print axioms interior_normal
end Helmholtz.Interfaces.RayForms
end
