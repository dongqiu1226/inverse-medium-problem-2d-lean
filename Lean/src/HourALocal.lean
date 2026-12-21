import HourAGradient

/-!
The first scaled derivative is bounded on the original row.
Clipping to the disk is done outside the support of the mask.
Large increments are handled by the supremum bound alone.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open MeasureTheory Set Metric Filter
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Paper.SmoothRows (RowFamily Total totalSolution anglesOf)
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.P1S5Kernel (direction dir_norm)
open scoped Real

variable {r : RowFamily} {U : Total} {n γ : Plane → ℝ}
    {G C h k P R A L : ℝ}

theorem mask_disk (hγ : plateau γ (9/8) (5/4)) (r : RowFamily) :
    masked γ (diskRow 2 r) = masked γ r := by
  funext x
  by_cases hx : ‖x‖ ≤ 2
  · rw [masked,masked,disk_eval hx]
  · simp [masked,hγ.2.2.2.2 x (by linarith)]

theorem masked_bounded (hγ : plateau γ (9/8) (5/4))
    (hr : rowControl (diskRow 2 r) R) (x : Plane) :
    ‖masked γ (diskRow 2 r) x‖ ≤ R := by
  rw [masked,norm_smul,Real.norm_of_nonneg (hγ.2.1 x).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hγ.2.1 x).2).trans (hr.2 _)

def gradPrice (G P C L R : ℝ) := (4+G*(1+P*C)+L)*R

theorem grad_le (hg : 0 ≤ G) (hp : 0 ≤ P) (hc : 0 ≤ C) (hl : 0 ≤ L) (hr : 0 ≤ R) :
    4*R ≤ gradPrice G P C L R :=
  mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ G*(1+P*C) by positivity]) hr

theorem masked_difference (grad : PoissonGradient G) (hg : 0 ≤ G) (hn : MediumBound n C)
    (hh : 0 < h) (hu : h ≤ 1/4) (hk : 0 < k) (hp : (h*k)^2 ≤ P)
    (ht : totalSolution n k U) (hr : ∀ x, anglesOf U r x)
    (hv : rowControl (diskRow 2 r) R)
    (hγ : plateau γ (9/8) (5/4)) (hL : 0 ≤ L) (hl : ∀ x y, |γ x-γ y| ≤ L*‖x-y‖)
    (x y : Plane) :
    h*‖masked γ (diskRow 2 r) y - masked γ (diskRow 2 r) x‖ ≤
      gradPrice G P C L R * ‖y-x‖ := by
  have hP := (sq_nonneg _).trans hp
  have hc := hn.pos.le
  have hR := (norm_nonneg _).trans (hv.2 0)
  have hD := grad_le hg hP hc hL hR
  by_cases hs : ‖y-x‖ ≤ h/2
  · rw [mask_disk hγ]
    by_cases hx : ‖x‖ ≤ 3/2
    · have hxy := row_interior grad hg hn hh hu hk hp ht hr hv x y hx hs
      have h₀ := hv.2 x
      rw [disk_eval (by linarith : ‖x‖ ≤ 2)] at h₀
      have he : masked γ r y - masked γ r x =
          γ y • (r y-r x) + (γ y-γ x) • r x := by rw [masked,masked,smul_sub,sub_smul]; abel
      rw [he]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hh.le).trans ?_
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (hγ.2.1 y).1,Real.norm_eq_abs,mul_add]
      have h₁ := (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg (r y-r x)) (hγ.2.1 y).2) hh.le).trans hxy
      have h₂ := (mul_le_of_le_one_left
        (show 0 ≤ |γ y-γ x| * ‖r x‖ by positivity) (show h ≤ 1 by linarith)).trans
          (mul_le_mul (hl y x) h₀ (norm_nonneg _) (by positivity))
      unfold gradPrice
      linarith only [h₁,h₂,mul_nonneg hR (norm_nonneg (y-x))]
    · have hy : 5/4 ≤ ‖y‖ := by
        have ht := norm_add_le (x-y) y
        rw [sub_add_cancel,norm_sub_rev] at ht
        linarith
      rw [masked,masked,hγ.2.2.2.2 _ hy,hγ.2.2.2.2 x (by linarith),zero_smul,zero_smul,
        sub_self,norm_zero,mul_zero]
      exact mul_nonneg (by linarith) (norm_nonneg _)
  · have he := (norm_sub_le (masked γ (diskRow 2 r) y) (masked γ (diskRow 2 r) x)).trans
      (add_le_add (masked_bounded hγ hv y) (masked_bounded hγ hv x))
    refine (mul_le_mul_of_nonneg_left he hh.le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    nlinarith

theorem smooth_original (grad : PoissonGradient G) (hg : 0 ≤ G) (hn : MediumBound n C)
    (hh : 0 < h) (hu : h ≤ 1/4) (hk : 0 < k) (hp : (h*k)^2 ≤ P)
    (ht : totalSolution n k U) (hr : ∀ x, anglesOf U r x)
    (hv : rowControl (diskRow 2 r) R) (hc : Continuous r)
    (hγ : plateau γ (9/8) (5/4)) (hL : 0 ≤ L) (hl : ∀ x y, |γ x-γ y| ≤ L*‖x-y‖) :
    Continuous (masked γ (diskRow 2 r)) ∧ Integrable (masked γ (diskRow 2 r)) ∧
      SmoothRows (masked γ (diskRow 2 r)) h (gradPrice G P C L R) := by
  have hcont : Continuous (masked γ (diskRow 2 r)) := by
    rw [mask_disk hγ]
    exact hγ.1.continuous.smul hc
  have hsup : HasCompactSupport (masked γ (diskRow 2 r)) := by
    apply HasCompactSupport.intro (isCompact_closedBall 0 (5/4))
    intro x hx
    rw [masked,hγ.2.2.2.2 x (by
      have : 5/4 < ‖x‖ := by simpa [mem_closedBall] using hx
      exact this.le),zero_smul]
  have hi : Integrable (masked γ (diskRow 2 r)) := hcont.integrable_of_hasCompactSupport hsup
  have hR := (norm_nonneg _).trans (hv.2 0)
  have hD := grad_le hg ((sq_nonneg _).trans hp) hn.pos.le hL hR
  have hb := masked_bounded hγ hv
  refine ⟨hcont,hi,⟨l1_bounded hi hb,fun x => (hb x).trans (by linarith)⟩,?_⟩
  intro j t ht' _ x
  have he := masked_difference grad hg hn hh hu hk hp ht hr hv hγ hL hl x (x+t • direction j)
  rw [add_sub_cancel_left,norm_smul,dir_norm,mul_one,Real.norm_of_nonneg ht'.le] at he
  rw [increment,norm_smul,Real.norm_of_nonneg (by positivity),mul_right_comm,
    ← div_eq_mul_inv]
  exact (div_le_iff₀ ht').mpr he

end Helmholtz.Nontrapping.ShellGain.Elliptic
end
