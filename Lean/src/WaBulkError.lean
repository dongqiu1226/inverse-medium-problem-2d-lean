import WaBulk

/-! Lemma 2.2. Componentwise estimates. No regularity of a second derivative
of the medium appears in the error. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

open Helmholtz.Direct.Cut (Resolvent Synthesis ResolventBound SynthesisBound)
open Helmholtz.Paper.SmoothRows (rawForced cutResolvent agreesOn)
open Helmholtz.Concentration Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding.Coarse Helmholtz.Concentration.Virial
open Helmholtz.Concentration.LocalResolvent (radiates)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae)
open Helmholtz.Direct.Comparison (Field diskNorm disk_extension WeakPartial)
variable {m f α : Coef} {R L M a c d k : ℝ} {x : Node}

theorem momentum_bound (u F : ℂ) : momentum u F ≤ 2*‖u‖*‖F‖ := by
  have h₁ : u.im*F.re ≤ ‖u‖*‖F‖ :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul (Complex.abs_im_le_norm _) (Complex.abs_re_le_norm _)
        (abs_nonneg _) (norm_nonneg _))
  have h₂ : -(u.re*F.im) ≤ ‖u‖*‖F‖ :=
    (neg_le_abs _).trans (by
      rw [abs_mul]
      exact mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
        (abs_nonneg _) (norm_nonneg _))
  unfold momentum
  linarith

theorem mix_bound (h : CoefficientCost m f α R L M)
    (hx : ‖x‖ ≤ R) (v : Node) {r t : ℝ} (ht : |t| ≤ r) :
    -(M*r*‖v‖) ≤ mix α x v t := by
  have hr := (abs_nonneg _).trans ht
  have he := mul_le_mul ht (h.mixing x hx v) (abs_nonneg _) hr
  rw [← abs_mul] at he
  unfold mix
  linarith [neg_le_abs (t*fderiv ℝ α x v)]

theorem pairing_bound (h : CoefficientCost m f α R L M)
    (hx : ‖x‖ ≤ R) (v : Node) {r s t e : ℝ} (ht : |t| ≤ r) (he : |e| ≤ s) :
    pairing m f α x v t e ≤ M*s*(‖v‖+r) := by
  have hs := (abs_nonneg _).trans he
  have hb : |drift m f x v + α x*t| ≤ M*‖v‖+M*r := by
    apply (abs_add_le _ _).trans
    apply add_le_add (h.drift x hx v)
    rw [abs_mul]
    exact mul_le_mul (h.weight x hx) ht (abs_nonneg _) ((abs_nonneg _).trans (h.weight x hx))
  unfold pairing
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact (mul_le_mul he hb (abs_nonneg _) hs).trans_eq (by ring))

theorem forcing_bound (h : CoefficientCost m f α R L M)
    (hx : ‖x‖ ≤ R) (hR : 0 < R) (hL : 0 ≤ L) (hk : 1 ≤ k)
    (u F : ℂ) (A B : Node) :
    2*(pairing m f α x A u.re F.re + pairing m f α x B u.im F.im)
         + 2*L*R*k*momentum u F ≤
      2*M*‖F‖*(‖A‖+‖B‖+3*k*‖u‖) := by
  have hM := le_trans (by positivity : 0 ≤ 2*L*R) h.trace
  have hk' : 0 ≤ k := zero_le_one.trans hk
  have h₁ := pairing_bound h hx A (Complex.abs_re_le_norm u) (Complex.abs_re_le_norm F)
  have h₂ := pairing_bound h hx B (Complex.abs_im_le_norm u) (Complex.abs_im_le_norm F)
  have h₃ := mul_le_mul_of_nonneg_left (momentum_bound u F) (by positivity : 0 ≤ 2*L*R*k)
  have h₄ := mul_le_mul_of_nonneg_right h.trace (by positivity : 0 ≤ k*‖u‖*‖F‖)
  have h₅ := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ M*‖u‖*‖F‖)
  linarith

#print axioms momentum_bound
#print axioms mix_bound
#print axioms pairing_bound
#print axioms forcing_bound
end Helmholtz.WaveWindow.Control
end
