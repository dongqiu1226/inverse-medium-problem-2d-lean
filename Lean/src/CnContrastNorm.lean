import CnQuadraticDual

/-!
Proposition 3.3 and Corollary 3.1. The negative half-order norm is computed
from the original unitary two-dimensional transform. Use only Plancherel on
continuous, compactly supported inputs. No estimate for a particular contrast
is included in that classical input.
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


def contrast (n m : Medium) (x : Plane) := (n x:ℂ)-(m x:ℂ)
def negative (n m : Medium) :=
  Real.sqrt (∫ ξ, powerEnergy (-1/2) (contrast n m) ξ)

def PlanePlancherel : Prop :=
  ∀ u v : Field, Continuous u → HasCompactSupport u → Continuous v → HasCompactSupport v →
    Integrable (fun ξ ↦ hat u ξ * conj (hat v ξ)) ∧
    (∫ x, u x*conj (v x)) = ∫ ξ, hat u ξ*conj (hat v ξ)

variable {n m : Medium} {f : Field}

theorem contrast_cont (hn : OriginalMedium n) (hm : OriginalMedium m) :
    Continuous (contrast n m) :=
  (Complex.continuous_ofReal.comp hn.1.continuous).sub
    (Complex.continuous_ofReal.comp hm.1.continuous)

theorem contrast_unit (hn : OriginalMedium n) (hm : OriginalMedium m) :
    InUnit (contrast n m) := by
  intro x hx
  simp [contrast,hn.edge hx,hm.edge hx]

theorem contrast_real (n m : Medium) (x : Plane) :
    conj (contrast n m x) = contrast n m x := by simp [contrast]

theorem negative_nn (n m : Medium) : 0 ≤ negative n m := Real.sqrt_nonneg _

theorem transform_square (h : PlanePlancherel) (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun ξ ↦ ‖hat f ξ‖^2) ∧
    (∫ ξ, ‖hat f ξ‖^2) = ∫ x, ‖f x‖^2 := by
  have he (z : ℂ) : z*conj z = ((‖z‖^2:ℝ):ℂ) := by
    rw [Complex.ofReal_pow, Complex.mul_conj']
  obtain ⟨hi,hq⟩ := h f f hf hs hf hs
  simp_rw [he] at hi hq
  have hi' := hi.norm
  simp only [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hi'
  rw [integral_complex_ofReal,integral_complex_ofReal] at hq
  exact ⟨hi',Complex.ofReal_injective hq.symm⟩

theorem negative_weight (f : Field) (ξ : Plane) :
    powerEnergy (-1/2) f ξ ≤ ‖hat f ξ‖^2 := by
  have hw : (1+‖ξ‖^2)^((-1/2):ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num)
  exact mul_le_of_le_one_left (sq_nonneg _) hw

theorem negative_energy (h : PlanePlancherel) (hn : OriginalMedium n) (hm : OriginalMedium m) :
    Sobolev (-1/2) (contrast n m) (negative n m) ∧
    negative n m ≤ diskNorm 1 (contrast n m) := by
  let u := contrast n m
  have hc : Continuous u := contrast_cont hn hm
  have hs : InUnit u := contrast_unit hn hm
  obtain ⟨hi,he⟩ := transform_square h hc hs.compact
  have ht : Continuous (hat u) := by
    have hh := Helmholtz.Concentration.Shortening.Rounding.Trace.plane_hat_cont
      (hn.1.continuous.sub hm.1.continuous)
      ((hn.1.continuous.sub hm.1.continuous).integrable_of_hasCompactSupport
        (show HasCompactSupport (fun x ↦ n x-m x) from by
          apply (isCompact_closedBall (0:Plane) 1).of_isClosed_subset
            (isClosed_tsupport _)
          apply closure_minimal _ Metric.isClosed_closedBall
          intro x hx
          rw [Metric.mem_closedBall,dist_zero_right]
          exact le_of_not_gt fun h ↦ hx (by simp [hn.edge h.le,hm.edge h.le])))
    have hu : u = Helmholtz.Concentration.Shortening.Rounding.Trace.lifted (n - m) := by
      funext x
      simp [u,contrast,Helmholtz.Concentration.Shortening.Rounding.Trace.lifted]
    rw [hu]
    exact hh
  have hc' : Continuous (powerEnergy (-1/2) u) := by
    unfold powerEnergy
    exact ((show Continuous (fun ξ : Plane ↦ 1+‖ξ‖^2) by fun_prop).rpow_const
      (p := (-1/2:ℝ)) (fun ξ => Or.inl (by positivity))).mul
      (ht.norm.pow 2)
  have hj : Integrable (powerEnergy (-1/2) u) := by
    apply hi.mono' hc'.aestronglyMeasurable
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (power_nn _ _ _)]
    exact negative_weight u ξ
  have hv : (∫ x, ‖u x‖^2) = ∫ x in ball 1, ‖u x‖^2 := by
    rw [← integral_indicator (show MeasurableSet (ball 1) from measurableSet_ball)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ ball 1
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx,hs x (by rw [mem_ball] at hx; linarith)]
      simp
  refine ⟨⟨hj,?_⟩,Real.sqrt_le_sqrt ((integral_mono hj hi (negative_weight u)).trans_eq
    (he.trans hv))⟩
  exact le_of_eq (Real.sq_sqrt (integral_nonneg (power_nn _ _))).symm

#print axioms contrast_cont
#print axioms contrast_unit
#print axioms contrast_real
#print axioms negative_nn
#print axioms transform_square
#print axioms negative_weight
#print axioms negative_energy

end Helmholtz.Direct.Comparison
end
