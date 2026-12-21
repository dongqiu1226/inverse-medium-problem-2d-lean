import ScMeasuredRows
import ScGeometricMiss
import ScWindowKernel

/-!
Lemma 4.6, lines 958–967 and 1094–1096. The geometry from
line 1037 removes one factor at long times. Only one order
O(h) of the separated kernel is needed when its companion is
O(h⁻²). A common compact region supplies the Schur bound.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph


def pieceIntegrand (h : ℝ) (a : ℝ → ℝ) (W V : Kernel) (x y : Plane) (t : ℝ) : ℂ :=
  ((h/(2*Real.pi):ℝ):ℂ) * (a t:ℂ) * W t x y * V (-t) x y

def piece (h T : ℝ) (a : ℝ → ℝ) (W V : Kernel) (x y : Plane) : ℂ :=
  ∫ t in Icc (-T) T, pieceIntegrand h a W V x y t

def wholeWeight («ω» : ℝ → ℝ) := fun t ↦ («ω» t)^2
def shortWeight («ω» α : ℝ → ℝ) := fun t ↦ α t * («ω» t)^2
def longWeight («ω» α : ℝ → ℝ) := fun t ↦ (1-α t) * («ω» t)^2

variable {h T τ C D : ℝ} {«ω» α : ℝ → ℝ} {W V : Kernel}

theorem piece_integrable (h T : ℝ) {a : ℝ → ℝ} (ha : Continuous a)
    (hw : joint W) (hv : joint V) (x y : Plane) :
    IntegrableOn (pieceIntegrand h a W V x y) (Icc (-T) T) := by
  unfold joint at hw hv
  have h1 : Continuous (fun t ↦ W t x y) :=
    hw.comp (continuous_id.prodMk (show Continuous (fun _ : ℝ ↦ (x,y)) from continuous_const))
  have h2 : Continuous (fun t ↦ V (-t) x y) :=
    hv.comp (continuous_id.neg.prodMk (show Continuous (fun _ : ℝ ↦ (x,y)) from continuous_const))
  refine ContinuousOn.integrableOn_compact isCompact_Icc (Continuous.continuousOn ?_)
  unfold pieceIntegrand
  exact ((continuous_const.mul (Complex.continuous_ofReal.comp ha)).mul h1).mul h2

theorem piece_measurable (h T : ℝ) {a : ℝ → ℝ} (ha : Continuous a)
    (hw : joint W) (hv : joint V) :
    Measurable (Function.uncurry (piece h T a W V)) := by
  unfold joint at hw hv
  have h1 : Continuous (fun q : (Plane × Plane) × ℝ ↦ W q.2 q.1.1 q.1.2) :=
    hw.comp (continuous_snd.prodMk continuous_fst)
  have h2 : Continuous (fun q : (Plane × Plane) × ℝ ↦ V (-q.2) q.1.1 q.1.2) :=
    hv.comp (continuous_snd.neg.prodMk continuous_fst)
  let F := fun q : (Plane × Plane) × ℝ ↦ pieceIntegrand h a W V q.1.1 q.1.2 q.2
  have hc : Continuous F :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp (ha.comp continuous_snd))).mul h1).mul h2
  refine StronglyMeasurable.measurable ?_
  exact hc.stronglyMeasurable.integral_prod_right'

theorem split_piece (h T : ℝ) (hω : Continuous «ω») (ha : Continuous α)
    (hw : joint W) (hv : joint V) (x y : Plane) :
    piece h T (wholeWeight «ω») W V x y - piece h T (shortWeight «ω» α) W V x y =
      piece h T (longWeight «ω» α) W V x y := by
  have h1 : Continuous (wholeWeight «ω») := hω.pow 2
  have h2 : Continuous (shortWeight «ω» α) := ha.mul (hω.pow 2)
  unfold piece
  rw [← integral_sub (piece_integrable h T h1 hw hv x y)
    (piece_integrable h T h2 hw hv x y)]
  apply integral_congr_ae
  filter_upwards with t
  unfold pieceIntegrand wholeWeight shortWeight longWeight
  push_cast
  ring


def longCost (C D T : ℝ) :=
  (volume (Icc (-T) T)).toReal * (D*C*C/(2*Real.pi))

theorem long_cost_nonneg (hD : 0 ≤ D) (C T : ℝ) : 0 ≤ longCost C D T := by
  unfold longCost
  rw [show D*C*C = D*C^2 by ring]
  positivity

theorem diagonal_piece (hh : 0 < h) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hω : Continuous «ω») (ha : Continuous α)
    (hleft : ∀ t ∈ Icc (-T) T, |t| < τ → α t = 1)
    (hweight : ∀ t ∈ Icc (-T) T, |longWeight «ω» α t| ≤ D)
    (hw : joint W) (hv : joint V)
    (hW : ∀ t ∈ Icc (-T) T, τ ≤ |t| → ∀ x y, ‖W t x y‖ ≤ C*h)
    (hV : ∀ t ∈ Icc (-T) T, ∀ x y, ‖V t x y‖ ≤ C*(h⁻¹)^2)
    (x y : Plane) :
    ‖piece h T (longWeight «ω» α) W V x y‖ ≤ longCost C D T := by
  have h1 : Continuous (longWeight «ω» α) := (continuous_const.sub ha).mul (hω.pow 2)
  have hi := piece_integrable h T h1 hw hv x y
  let A := D*C*C/(2*Real.pi)
  have hu : 0 ≤ A := by unfold A; positivity
  have hi' : IntegrableOn (fun _ : ℝ ↦ A) (Icc (-T) T) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ _ : ℝ in Icc (-T) T, A := by
      apply integral_mono_ae hi.norm hi'
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rcases lt_or_ge |t| τ with hl | hl
      · simpa [pieceIntegrand,longWeight,hleft _ ht hl] using hu
      have ht' : -t ∈ Icc (-T) T := ⟨by linarith [ht.2],by linarith [ht.1]⟩
      rw [pieceIntegrand,norm_mul,norm_mul,norm_mul,Complex.norm_real,
        Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < h/(2*Real.pi))]
      refine (mul_le_mul (mul_le_mul
        (mul_le_mul_of_nonneg_left (hweight _ ht) (by positivity))
        (hW _ ht hl x y) (norm_nonneg _) (by positivity))
        (hV _ ht' x y) (norm_nonneg _) (by positivity)).trans_eq ?_
      unfold A
      field_simp [hh.ne',Real.pi_ne_zero] <;> ring
    _ = _ := by rw [setIntegral_const,smul_eq_mul]; rfl

theorem diagonal_from_miss {m : Fn} {A B : Set Phase} {d : ℝ}
    (hh : 0 < h) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hω : Continuous «ω») (ha : Continuous α)
    (hleft : ∀ t ∈ Icc (-T) T, |t| < τ → α t = 1)
    (hweight : ∀ t ∈ Icc (-T) T, |longWeight «ω» α t| ≤ D)
    (hw : joint W) (hv : joint V)
    (hmiss : ∀ t, τ ≤ |t| → |t| ≤ T → ¬ FlowNear m d t A B)
    (hprop : ∀ t ∈ Icc (-T) T, ¬ FlowNear m d t A B → ∀ x y, ‖W t x y‖ ≤ C*h)
    (hV : ∀ t ∈ Icc (-T) T, ∀ x y, ‖V t x y‖ ≤ C*(h⁻¹)^2) (x y : Plane) :
    ‖piece h T (wholeWeight «ω») W V x y - piece h T (shortWeight «ω» α) W V x y‖
      ≤ longCost C D T := by
  rw [split_piece h T hω ha hw hv]
  exact diagonal_piece hh hc hd hω ha hleft hweight hw hv
    (fun t ht hl ↦ hprop _ ht (hmiss _ hl (abs_le.mpr ht))) hV x y

#print axioms piece_integrable
#print axioms piece_measurable
#print axioms split_piece
#print axioms long_cost_nonneg
#print axioms diagonal_piece
#print axioms diagonal_from_miss

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
