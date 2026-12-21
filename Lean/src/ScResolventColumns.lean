import ScDiskColumns
import CoPhysicalSource
import CoCutEquation

/-!
Lemma 4.7, lines 1126–1134. Use the resolvent on the
original medium. The sign is the one in differenceWave, so
the angular field of this difference is smooth minus original.
Only the disk, not a global L² outgoing field, is used.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


variable {s r : RowFamily} {v u : Total} {F q : Signal}
variable {m n : Medium} {R : Resolvent} {k d L A : ℝ} {g : CircleL2}

theorem disk_source (hs : ∀ x, ‖x‖ ≤ L → anglesOf v s x)
    (hq : ∀ᵐ x : Plane, q x = ((m x - n x:ℝ):ℂ))
    (ho : ∀ x, L < ‖x‖ → m x = n x)
    (hf : ∀ᵐ x : Plane, F x = sourceWave n m v g x) :
    (∫ x, ‖inner ℂ g (multiplyRow q (diskRow L s) x)‖^2) =
      (2*Real.pi)^2 * ‖F‖^2 := by
  rw [signal_energy,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hf,hq] with x hx hy
  by_cases hb : ‖x‖ ≤ L
  · rw [multiplyRow,disk_eval hb,inner_smul_right,norm_mul,
      angle_norm (hs x hb),hy,hx,← mul_pow]
    unfold sourceWave
    change _ = (2*Real.pi*‖((m x:ℂ) - (n x:ℂ))*synthesisValue v g x‖)^2
    rw [Complex.ofReal_sub,norm_mul]
    ring
  have he := ho x (lt_of_not_ge hb)
  rw [multiplyRow,disk_zero hb,hx]
  simp [sourceWave,Helmholtz.Concentration.LocalResolvent.errorSource,he]

theorem difference_norm {x : Plane} (hs : anglesOf v s x) (hr : anglesOf u r x)
    (g : CircleL2) :
    ‖inner ℂ g (s x-r x)‖ = (2*Real.pi)*‖differenceWave u v g x‖ := by
  rw [norm_inner_symm,inner_sub_left,angle_value hs,angle_value hr,
    ← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rfl

theorem disk_difference (hs : ∀ x, ‖x‖ ≤ L → anglesOf v s x)
    (hr : ∀ x, ‖x‖ ≤ L → anglesOf u r x)
    (hΔ : boundedRow (diskRow L s - diskRow L r))
    (hF : agreesOn (differenceWave u v g) F L) :
    (∫ x, ‖inner ℂ g ((diskRow L s - diskRow L r) x)‖^2) ≤
      (2*Real.pi)^2*‖F‖^2 := by
  rw [signal_energy,← integral_const_mul]
  apply integral_mono_ae (column_integrable hΔ g)
    ((Lp.memLp F).norm.integrable_sq.const_mul _)
  filter_upwards [hF] with x hx
  by_cases hb : ‖x‖ ≤ L
  · rw [Pi.sub_apply,disk_eval hb,disk_eval hb,difference_norm (hs x hb) (hr x hb),
      hx hb,mul_pow]
  rw [Pi.sub_apply,disk_zero hb,disk_zero hb,sub_zero,inner_zero_right,
    norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  positivity

theorem resolvent_column (hk : 0 < k) (hR : ‖R‖ ≤ A/k) (F : Signal) :
    ‖((k:ℂ)^2) • R F‖ ≤ A*k*‖F‖ := by
  rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
  calc
    _ ≤ k^2*(A/k*‖F‖) := mul_le_mul_of_nonneg_left
      ((R.le_opNorm F).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))) (sq_nonneg _)
    _ = _ := by field_simp [hk.ne'] <;> ring


/-- Paper 4.7, line 1126. The factor k comes from k² times a cut resolvent.
An L² representative of the source is supplied by Lemma 4.5. -/
theorem physical_transfer (hk : 0 < k)
    (hR : cutResolvent R n k d L) (ha : ‖R‖ ≤ A/k)
    (hu : totalSolution n k u) (hv : totalSolution m k v)
    (hs : ∀ x, ‖x‖ ≤ L → anglesOf v s x)
    (hr : ∀ x, ‖x‖ ≤ L → anglesOf u r x)
    (hΔ : boundedRow (diskRow L s - diskRow L r))
    (hq : ∀ᵐ x : Plane, q x = ((m x - n x:ℝ):ℂ))
    (ho : ∀ x, L < ‖x‖ → m x = n x)
    (hsup : ∀ g, tsupport (sourceWave n m v g) ⊆ Metric.closedBall (0:Plane) d)
    (hf : ∀ g, ∃ F : Signal, ∀ᵐ x : Plane, F x = sourceWave n m v g x) :
    columnTransfer (multiplyRow q (diskRow L s)) (diskRow L s - diskRow L r) (A*k) := by
  intro g
  obtain ⟨F,hf'⟩ := hf g
  obtain ⟨hc,he,ho'⟩ := physical_difference hu hv g
  have hD := resolvent_representation hk hR hc (hsup g) hf' he ho'
  rw [disk_source hs hq ho hf']
  refine (disk_difference hs hr hΔ hD).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (resolvent_column hk ha F) 2) (sq_nonneg _)).trans_eq ?_
  ring

#print axioms disk_source
#print axioms difference_norm
#print axioms disk_difference
#print axioms resolvent_column
#print axioms physical_transfer

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
