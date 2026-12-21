import CnLocalProduct
import CnEntireInput

/-!
Proposition 3.3. Promote the contrast pairing to a continuous complex
bilinear form on the whole-plane L² space, and identify it with the
integral on B₁ for the actual restricted representatives from Lemma 3.1.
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

open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk unit_ae unit_inverse inverse_product)

open Helmholtz.Concentration (hat)
open Helmholtz.Concentration.Shortening.Rounding.Trace (powerEnergy power_nn Sobolev)


def l2Term (n m : Medium) (u v : Space) (x : Plane) := contrast n m x*u x*v x

def interaction (n m : Medium) (u v : Space) := ∫ x, l2Term n m u v x

variable {n m : Medium} {B : ℝ}

theorem contrast_le (h₁ : ∀ x, |n x-1| ≤ B) (h₂ : ∀ x, |m x-1| ≤ B) (x : Plane) :
    ‖contrast n m x‖ ≤ 2*B := by
  rw [contrast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have h₀ := abs_le.mp (h₁ x)
  have h₃ := abs_le.mp (h₂ x)
  exact abs_le.mpr ⟨by linarith [h₀.1,h₃.2],by linarith [h₀.2,h₃.1]⟩

theorem l2_term (hn : OriginalMedium n) (hm : OriginalMedium m)
    (h₁ : ∀ x, |n x-1| ≤ B) (h₂ : ∀ x, |m x-1| ≤ B) (u v : Space) :
    Integrable (l2Term n m u v) ∧ ‖interaction n m u v‖ ≤ 2*B*‖u‖*‖v‖ := by
  obtain ⟨hi,he⟩ := plane_product u v
  have hh (x) : ‖l2Term n m u v x‖ ≤ 2*B*(‖u x‖*‖v x‖) := by
    rw [l2Term,norm_mul,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (contrast_le h₁ h₂ x) (by positivity)
  have hj := hi.const_mul (2*B)
  have h₃ : Integrable (l2Term n m u v) := hj.mono'
    (((contrast_cont hn hm).aestronglyMeasurable.mul
      (Lp.memLp u).aestronglyMeasurable).mul (Lp.memLp v).aestronglyMeasurable)
    (Eventually.of_forall hh)
  have hB := (norm_nonneg _).trans (contrast_le h₁ h₂ 0)
  refine ⟨h₃,(norm_integral_le_integral_norm _).trans
    ((integral_mono h₃.norm hj hh).trans ?_)⟩
  rw [integral_const_mul,mul_assoc (2*B)]
  exact mul_le_mul_of_nonneg_left he hB

theorem interaction_form (hn : OriginalMedium n) (hm : OriginalMedium m)
    (h₁ : ∀ x, |n x-1| ≤ B) (h₂ : ∀ x, |m x-1| ≤ B) :
    ∃ P : Space →L[ℂ] Space →L[ℂ] ℂ, ∀ u v, P u v = interaction n m u v := by
  have hi := l2_term hn hm h₁ h₂
  have hs (u v) : interaction n m u v = interaction n m v u := by
    unfold interaction l2Term
    apply integral_congr_ae
    filter_upwards with x
    ring
  have ha (u v w) : interaction n m (u+v) w = interaction n m u w+interaction n m v w := by
    unfold interaction
    rw [← integral_add (hi _ _).1 (hi _ _).1]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u v] with x hx
    simp only [l2Term,hx,Pi.add_apply]
    ring
  have hc (c : ℂ) (u v) : interaction n m (c • u) v = c • interaction n m u v := by
    unfold interaction
    rw [smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c u] with x hx
    simp only [l2Term,hx,Pi.smul_apply,smul_eq_mul]
    ring
  let P : Space →ₗ[ℂ] Space →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ (interaction n m) ha hc
    (fun u v w ↦ by rw [hs u (v+w),ha,hs v u,hs w u])
    (fun c u v ↦ by rw [hs u (c • v),hc,hs v u])
  exact ⟨P.mkContinuous₂ (2*B) (fun u v ↦ (hi u v).2),fun _ _ ↦ rfl⟩

theorem interaction_disk (hn : OriginalMedium n) (hm : OriginalMedium m)
    {u v : Field} (hu : Continuous u) (hv : Continuous v) :
    interaction n m (onBall 6 u hu) (onBall 6 v hv) = pair n m u v := by
  rw [interaction,spatial_plane hn hm]
  apply integral_congr_ae
  filter_upwards [ball_ae 6 u hu,ball_ae 6 v hv] with x hx hy
  rw [l2Term,hx,hy,contrastWeight,contrast]
  rcases lt_or_ge ‖x‖ 6 with h|h
  · rw [Set.indicator_of_mem (mem_ball.mpr h),Set.indicator_of_mem (mem_ball.mpr h)]
  · simp [hn.edge (by linarith : 1 ≤ ‖x‖),hm.edge (by linarith : 1 ≤ ‖x‖)]

#print axioms contrast_le
#print axioms l2_term
#print axioms interaction_form
#print axioms interaction_disk

end Helmholtz.Direct.Comparison
end
