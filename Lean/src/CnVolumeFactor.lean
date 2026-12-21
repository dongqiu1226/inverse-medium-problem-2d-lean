import CnDiskNorm
import CoCutEquation

/-!
Lemma 3.2, lines 636–642. Subtract the four distributional identities
before estimating the local error. The terms with source S cancel exactly,
and the coefficient load depends only on the free approximation error.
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


def defect (n : Medium) (k : ℝ) (w : Field) (x : Plane) :=
  (k:ℂ)^2 * ((n x:ℂ)-1) * w x

def adjust (w v t p : Field) := w-v-(t-p)

variable {n : Medium} {k : ℝ} {w v t p S : Field}

theorem distribution_factor (hw : rawForced k n w S) (hv : rawForced k 1 v S)
    (ht : rawForced k n t 0) (hp : rawForced k 1 p 0) :
    rawForced k n (adjust w v t p) (defect n k (v-p)) := by
  intro φ hφ hφ'
  let b := fun (m : Medium) (u f : Field) (x : Plane) ↦
    u x*(-lap φ x-(k:ℂ)^2*(m x:ℂ)*φ x) - f x*φ x
  have he : b n (adjust w v t p) (defect n k (v-p)) =
      b n w S - b 1 v S - (b n t 0 - b 1 p 0) := by
    funext x
    simp only [b,adjust,defect,Pi.sub_apply,Pi.zero_apply,Pi.one_apply,Complex.ofReal_one]
    ring
  obtain ⟨hw₁,hw₂⟩ := hw φ hφ hφ'
  obtain ⟨hv₁,hv₂⟩ := hv φ hφ hφ'
  obtain ⟨ht₁,ht₂⟩ := ht φ hφ hφ'
  obtain ⟨hp₁,hp₂⟩ := hp φ hφ hφ'
  change Integrable (b n (adjust w v t p) (defect n k (v-p))) ∧
    (∫ x, b n (adjust w v t p) (defect n k (v-p)) x) = 0
  rw [he]
  refine ⟨(hw₁.sub hv₁).sub (ht₁.sub hp₁),?_⟩
  unfold b
  refine (integral_sub (hw₁.sub hv₁) (ht₁.sub hp₁)).trans ?_
  refine (congrArg₂ (· - ·) (integral_sub hw₁ hv₁) (integral_sub ht₁ hp₁)).trans ?_
  rw [hw₂,hv₂,ht₂,hp₂]
  ring

theorem defect_continuous (hn : Continuous n) (k : ℝ) (hv : Continuous v) :
    Continuous (defect n k v) :=
  (continuous_const.mul ((Complex.continuous_ofReal.comp hn).sub continuous_const)).mul hv

theorem defect_zero (hf : ∀ x, 1 < ‖x‖ → n x = 1) (k : ℝ) (v : Field) :
    ∀ x, 1 < ‖x‖ → defect n k v x = 0 := by
  intro x hx
  simp [defect,hf x hx]

theorem defect_size (k : ℝ) {B E : ℝ} (hn : ∀ x, |n x-1| ≤ B)
    (hf : ∀ x, 1 < ‖x‖ → n x = 1) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hv : ∀ x, ‖x‖ ≤ 9/8 → ‖v x‖ ≤ E) (x : Plane) :
    ‖defect n k v x‖ ≤ k^2*B*E := by
  rcases le_or_gt ‖x‖ 1 with hx|hx
  · rw [defect,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hn x) (sq_nonneg k))
      (hv x (by linarith)) (norm_nonneg _) (by positivity)
  · rw [defect_zero hf k v x hx,norm_zero]
    positivity

#print axioms distribution_factor
#print axioms defect_continuous
#print axioms defect_zero
#print axioms defect_size

end Helmholtz.Direct.Comparison
end
