import WaBulkError

/-! Lemma 2.2, replacement for lines 463–480. Pointwise positive commutator
on the physical disk, after subtracting the outgoing flux. -/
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
variable {m f α γ : Coef} {R L M a c d k : ℝ} {x : Node}

def coercive (a c : ℝ) := min c (c*a)

theorem positive_floor (ha : 0 < a) (hc : 0 < c) : 0 < coercive a c :=
  lt_min hc (mul_pos hc ha)

theorem bulk_lower (ha : 0 < a) (hc : 0 < c) (hp : ∀ x, a ≤ m x)
    (hγ : ∀ x, c ≤ γ x) (hv : CurvatureFloor m f γ R) (h : CoefficientCost m f (weight m f γ) R L M)
    (hx : ‖x‖ ≤ R) (hR : 0 < R) (hL : 0 ≤ L)
    (hk : threshold (coercive a c) M ≤ k) (u F : ℂ) (A B : Node) :
    (coercive a c)/2*((k*‖u‖)^2-(resolventFactor (coercive a c) M*‖F‖)^2) ≤
      density m f (weight m f γ) k x A B u F - 2*L*R*k*momentum u F := by
  have hM := le_trans (by positivity : 0 ≤ 2*L*R) h.trace
  have hp' : ∀ x, 0 < m x := fun y ↦ ha.trans_le (hp y)
  apply (rellich_budget (positive_floor ha hc) hM hk ‖u‖ ‖F‖ ‖A‖ ‖B‖).trans
  have h₁ := kinetic_pos hp' hv ((show coercive a c ≤ c from min_le_left _ _).trans (hγ x)) hx A
  have h₂ := kinetic_pos hp' hv ((show coercive a c ≤ c from min_le_left _ _).trans (hγ x)) hx B
  have h₃ := mul_le_mul_of_nonneg_right
    (potential_pos (f:=f) ha hp x (hc.trans_le (hγ x))
      ((show coercive a c ≤ c*a from min_le_right _ _).trans
        (mul_le_mul_of_nonneg_right (hγ x) ha.le)))
    (sq_nonneg (k*‖u‖))
  have h₄ := mix_bound h hx A (Complex.abs_re_le_norm u)
  have h₅ := mix_bound h hx B (Complex.abs_im_le_norm u)
  have h₆ := forcing_bound h hx hR hL ((le_max_left _ _).trans hk) u F A B
  unfold density
  linarith

#print axioms positive_floor
#print axioms bulk_lower
end Helmholtz.WaveWindow.Control
end
