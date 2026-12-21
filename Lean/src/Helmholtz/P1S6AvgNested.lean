import Mathlib.Analysis.Convolution
import Helmholtz.P1S6AvgGain

/-! Lemma 6.3, lines 2513–2555. Class C. Two nested spatial cutoffs yield exact absorption of their momentum averages. This identity will replace Taylor moment expansions. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Cutoff
open MeasureTheory Filter
open scoped Topology

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure E}

variable [SFinite μ] [Measure.IsAddRightInvariant μ]
  {φ ψ : E → ℝ} {f : E × E → ℝ}

def Nested (μ : Measure E) (φ ψ : E → ℝ) :=
  ∀ z, (∫ y, φ y * ψ (z-y) ∂μ) = ψ z

theorem absorb_avg (hφ : Density μ φ) (hψ : Density μ ψ) (hs : Nested μ φ ψ)
    (hf : Continuous f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) (t : ℝ) :
    avg μ φ t (avg μ ψ t f) = avg μ ψ t f := by
  funext x
  let g (p : E × E) := φ p.2 * ψ (p.1-p.2) * f (x-shift t p.1)
  have hi : Integrable g (μ.prod μ) := by
    have ha : Integrable (fun p : E × E => φ p.2 * ψ (p.1-p.2)) (μ.prod μ) :=
      hφ.integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hψ.integrable
    have hc : Continuous (fun p : E × E => f (x-shift t p.1)) :=
      hf.comp (continuous_const.sub ((shift_cont t).comp continuous_fst))
    exact ha.mul_bdd hc.aestronglyMeasurable (ae_of_all _ fun _ => hb _)
  have hh (y : E) :
      φ y * (avg μ ψ t f (x-shift t y)) = ∫ z, g (z,y) ∂μ := by
    let G := fun z => ψ z * f (x-shift t y-shift t z)
    change φ y * (∫ z, G z ∂μ) = _
    rw [← integral_sub_right_eq_self G y,← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    have he : shift t (z-y) = shift t z - shift t y := by
      unfold shift
      ext <;> simp [smul_sub]
    simp only [G,g,he,show x-shift t y-(shift t z-shift t y) = x-shift t z by abel,mul_assoc]
  have ht (z : E) : (∫ y, g (z,y) ∂μ) = ψ z * f (x-shift t z) := by
    simp only [g,integral_mul_const,hs z]
  change (∫ y, φ y * avg μ ψ t f (x-shift t y) ∂μ) =
    ∫ z, ψ z * f (x-shift t z) ∂μ
  simp_rw [hh]
  rw [← integral_integral_swap hi]
  simp_rw [ht]


#print axioms Nested
#print axioms absorb_avg
end Cutoff
end Helmholtz.Instability.P1Flow

