import ScSobolevRows
import CoPhysicalAngle
import CoWeakInterior

/-!
Lemma 4.7. Restrict each angular row to the actual disk
before using the resolvent identity. No claim is made about
a global L² total field.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


def diskRow (L : ℝ) (r : RowFamily) (x : Plane) : CircleL2 :=
  if ‖x‖ ≤ L then r x else 0

variable {L K B C k : ℝ} {r s : RowFamily} {u w : Total} {g : CircleL2}

theorem disk_eval {x : Plane} (hx : ‖x‖ ≤ L) :
    diskRow L r x = r x := if_pos hx

theorem disk_zero {x : Plane} (hx : ¬ ‖x‖ ≤ L) :
    diskRow L r x = 0 := if_neg hx

theorem disk_bounded (hm : AEStronglyMeasurable r volume) (hc : 0 ≤ C)
    (h : ∀ x, ‖x‖ ≤ L → ‖r x‖ ≤ C) :
    boundedRow (diskRow L r) ∧ ∀ x, ‖diskRow L r x‖ ≤ C := by
  let S := Metric.closedBall (0:Plane) L
  have hs : IsCompact S := isCompact_closedBall _ _
  have he : diskRow L r = S.indicator r := by
    classical
    funext x
    by_cases hx : ‖x‖ ≤ L <;> simp [diskRow,S,indicator,Metric.mem_closedBall,hx]
  have hm' : AEStronglyMeasurable (diskRow L r) volume := by
    rw [he]
    exact hm.indicator hs.measurableSet
  have hb (x : Plane) : ‖diskRow L r x‖ ≤ C := by
    by_cases hx : ‖x‖ ≤ L
    · rw [disk_eval hx]
      exact h x hx
    rw [disk_zero hx,norm_zero]
    exact hc
  have hi : Integrable (S.indicator (fun _ ↦ C^2)) :=
    (integrable_indicator_iff hs.measurableSet).mpr
      (continuous_const.continuousOn.integrableOn_compact hs)
  refine ⟨⟨hm',hi.mono_nonneg (hm'.norm.pow 2)
    (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_⟩,hb⟩
  filter_upwards with x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
  rw [indicator_of_notMem hx,he,indicator_of_notMem hx]
  simp

theorem row_from_mass (hr : ∀ x, ‖x‖ ≤ L → anglesOf u r x)
    (hm : AEStronglyMeasurable r volume)
    (h : ∀ x, ‖x‖ ≤ L → angleMass u x ≤ C) :
    let B := Real.sqrt (C*(2*Real.pi))
    boundedRow (diskRow L r) ∧ ∀ x, ‖diskRow L r x‖ ≤ B := by
  apply disk_bounded hm (Real.sqrt_nonneg _)
  intro x hx
  have hs := h x hx
  rw [angular_mass (hr x hx)] at hs
  exact Real.le_sqrt_of_sq_le ((div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mp hs)

theorem angle_value {x : Plane} (hr : anglesOf u r x) (g : CircleL2) :
    inner ℂ (r x) g = ((2*Real.pi:ℝ):ℂ) * synthesisValue u g x := by
  rw [angular_pairing hr]
  change _ = _ * (inner ℂ (r x) g / ((2*Real.pi:ℝ):ℂ))
  have hp : ((2*Real.pi:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp [hp]

theorem angle_norm {x : Plane} (hr : anglesOf u r x) (g : CircleL2) :
    ‖inner ℂ g (r x)‖ = (2*Real.pi) * ‖synthesisValue u g x‖ := by
  rw [norm_inner_symm,angle_value hr,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity)]

theorem disk_columns (hr : ∀ x, ‖x‖ ≤ L → anglesOf u r x)
    (hm : boundedRow (diskRow L r)) (hk : 0 ≤ K)
    (h : ∀ g, ∃ v : Signal, agreesOn (synthesisValue u g) v L ∧ ‖v‖ ≤ K*‖g‖) :
    ColumnBound (diskRow L r) (2*Real.pi*K) := by
  intro g
  obtain ⟨v,hv,hv'⟩ := h g
  have hi := column_integrable hm g
  have hi' := (Lp.memLp v).norm.integrable_sq.const_mul ((2*Real.pi)^2)
  refine ⟨hi,(integral_mono_ae hi hi' ?_).trans ?_⟩
  · filter_upwards [hv] with x hx
    by_cases hy : ‖x‖ ≤ L
    · rw [disk_eval hy,angle_norm (hr x hy),hx hy,mul_pow]
    rw [disk_zero hy,inner_zero_right,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity
  rw [integral_const_mul,← signal_energy]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hv' 2) (sq_nonneg _)).trans_eq ?_
  ring

#print axioms disk_eval
#print axioms disk_zero
#print axioms disk_bounded
#print axioms row_from_mass
#print axioms angle_value
#print axioms angle_norm
#print axioms disk_columns

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
