import HourADifference
import ScInteractionDelta
import WFA2Arc

/-! Angular contraction at one frequency, manuscript lines 1340–1347.
The first factor is estimated on columns. The second factor is estimated
pointwise on rows. Both orientations use the same two-angle test. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain
open MeasureTheory Filter
open Helmholtz.P1S5Kernel (direction)
open Helmholtz.Radial.Circle (CircleL2 ν)
open Helmholtz.Paper.SmoothRows (RowFamily)
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open scoped ComplexConjugate

def rowTest (rev : Bool) (z : TwoAngles) (r s : RowFamily) (x : Plane) :=
  inner ℂ z (orderedTensor rev (r x) (s x))

def HighRows (r : RowFamily) (h M : ℝ) : Prop :=
  boundedRow r ∧ ColumnBound r M ∧
    ∀ j : Fin 2, ∀ t : ℝ, 0 < t → t ≤ 1 → ColumnBound (increment h j t r) M

def SmoothRows (s : RowFamily) (h B : ℝ) : Prop :=
  rowControl s B ∧ ∀ j : Fin 2, ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∀ x : Plane, ‖increment h j t s x‖ ≤ B

variable {r s : RowFamily} {h M B : ℝ} {e : ℕ → CircleL2}

theorem shifted_boundedRow (hr : boundedRow r) (d : Plane) :
    boundedRow (fun x => r (x+d)) := by
  have hm : MemLp r 2 volume := (memLp_two_iff_integrable_sq_norm hr.1).mpr hr.2
  have hu := hm.comp_measurePreserving (measurePreserving_add_right (volume : Measure Plane) d)
  exact ⟨hu.aestronglyMeasurable,
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu⟩

theorem increment_boundedRow (hr : boundedRow r) (h : ℝ) (j : Fin 2) (t : ℝ) :
    boundedRow (increment h j t r) := by
  have hx := row_sub (shifted_boundedRow hr (t • direction j)) hr
  refine ⟨hx.1.const_smul (h*t⁻¹),?_⟩
  refine (hx.2.const_mul (‖h*t⁻¹‖^2)).congr ?_
  filter_upwards with x
  simp only [increment,norm_smul,mul_pow,Pi.sub_apply]

theorem rowTest_integrable (hr : boundedRow r) (hs : boundedRow s)
    (rev : Bool) (z : TwoAngles) : Integrable (rowTest rev z r s) := by
  have ht := contraction_integrable hr hs rev
  refine (ht.norm.const_mul ‖z‖).mono'
    (aestronglyMeasurable_const.inner ht.aestronglyMeasurable) ?_
  filter_upwards with x
  exact norm_inner_le_norm _ _

theorem rowTest_vector (he : circleBasis e) (hr : boundedRow r)
    (hc : ColumnBound r M) (hm : 0 ≤ M) (hs : rowControl s B)
    (rev : Bool) (z : TwoAngles) :
    ∃ u : Signal, (u : Plane → ℂ) =ᵐ[volume] rowTest rev z r s ∧
      ‖u‖ ≤ B*M*‖z‖ := by
  have hb := (norm_nonneg _).trans (hs.2 0)
  obtain ⟨hi,ht⟩ := marginal_contraction he hr hc rev z
  have hp (x : Plane) : ‖rowTest rev z r s x‖^2 ≤ B^2*‖tensorDual rev z (r x)‖^2 := by
    rw [rowTest,← tensor_duality,mul_comm,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hs.2 x) (norm_nonneg _))) 2
  have hg := (rowTest_integrable hr hs.1 rev z).aestronglyMeasurable
  have hu : Integrable (fun x => ‖rowTest rev z r s x‖^2) :=
    (hi.const_mul (B^2)).mono_nonneg (hg.norm.pow 2)
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hp)
  have hv := (memLp_two_iff_integrable_sq_norm hg).mpr hu
  let u : Signal := hv.toLp _
  have heq : (u : Plane → ℂ) =ᵐ[volume] rowTest rev z r s := hv.coeFn_toLp
  refine ⟨u,heq,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  have hsq : ‖u‖^2 = ∫ x, ‖rowTest rev z r s x‖^2 := by
    rw [signal_energy]
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    rw [hx]
  rw [hsq]
  refine (integral_mono hu (hi.const_mul (B^2)) hp).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq (by ring)

theorem tensor_sub_right (rev : Bool) (r s u : CircleL2) :
    orderedTensor rev r (s-u) = orderedTensor rev r s - orderedTensor rev r u :=
  map_sub (tensorMap rev r) _ _

theorem tensor_sub_left (rev : Bool) (r s u : CircleL2) :
    orderedTensor rev (r-s) u = orderedTensor rev r u - orderedTensor rev s u := by
  rw [change_slot rev,tensor_sub_right,change_slot (!rev),change_slot (!rev)]
  simp

theorem increment_rowTest (rev : Bool) (z : TwoAngles) (r s : RowFamily)
    (h : ℝ) (j : Fin 2) (t : ℝ) (x : Plane) :
    increment h j t (rowTest rev z r s) x =
      rowTest rev z (increment h j t r) (fun y => s (y+t • direction j)) x +
      rowTest rev z r (increment h j t s) x := by
  unfold increment rowTest
  have hs (v : CircleL2) : (h*t⁻¹) • v = ((h*t⁻¹:ℝ):ℂ) • v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (h*t⁻¹) v,Lp.coeFn_smul ((h*t⁻¹:ℝ):ℂ) v] with y hy hw
    rw [hy,hw,Pi.smul_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul]
  dsimp only
  rw [Complex.real_smul,hs,hs,weighted_tensor,ordered_smul,
    tensor_sub_left,tensor_sub_right,inner_smul_right,inner_smul_right,
    inner_sub_right,inner_sub_right]
  ring

/-- The derivative cost is twice the column cost since the scaled
difference can fall on either factor. -/
theorem rowTest_scaled (he : circleBasis e) (hr : HighRows r h M)
    (hm : 0 ≤ M) (hs : SmoothRows s h B) (rev : Bool) (z : TwoAngles) :
    ∃ u : Signal, (u : Plane → ℂ) =ᵐ[volume] rowTest rev z r s ∧
      ScaledL2 u h (2*(B*M*‖z‖)) := by
  obtain ⟨u,hu,hb⟩ := rowTest_vector he hr.1 hr.2.1 hm hs.1 rev z
  refine ⟨u,hu,(rowTest_integrable hr.1 hs.1.1 rev z).congr hu.symm,by
    linarith [norm_nonneg u],?_⟩
  intro j t ht ht'
  let d := t • direction j
  have hsc : rowControl (fun y => s (y+d)) B :=
    ⟨shifted_boundedRow hs.1.1 d,fun _ => hs.1.2 _⟩
  have hsd : rowControl (increment h j t s) B :=
    ⟨increment_boundedRow hs.1.1 h j t,hs.2 j t ht ht'⟩
  obtain ⟨f,hf,hf'⟩ := rowTest_vector he (increment_boundedRow hr.1 h j t)
    (hr.2.2 j t ht ht') hm hsc rev z
  obtain ⟨g,hg,hg'⟩ := rowTest_vector he hr.1 hr.2.1 hm hsd rev z
  refine ⟨f+g,(norm_add_le _ _).trans (by linarith),?_⟩
  have hq := (measurePreserving_add_right (volume : Measure Plane) d).quasiMeasurePreserving
  filter_upwards [hu,hq.ae_eq hu,hf,hg,Lp.coeFn_add f g] with x hx hx' hf₁ hg₁ ha
  change u (x+t • direction j) = rowTest rev z r s (x+t • direction j) at hx'
  rw [ha,Pi.add_apply,hf₁,hg₁]
  change rowTest rev z (increment h j t r) (fun y => s (y+t • direction j)) x +
    rowTest rev z r (increment h j t s) x = _
  rw [← increment_rowTest,increment,increment,hx,hx']

theorem scaledL2_add {u v : Signal} {N : ℝ} (hu : ScaledL2 u h M) (hv : ScaledL2 v h N) :
    ScaledL2 (u+v) h (M+N) := by
  refine ⟨(hu.1.add hv.1).congr (Lp.coeFn_add _ _).symm,
    (norm_add_le _ _).trans (add_le_add hu.2.1 hv.2.1),?_⟩
  intro j t ht ht'
  obtain ⟨f,hf,he⟩ := hu.2.2 j t ht ht'
  obtain ⟨g,hg,he'⟩ := hv.2.2 j t ht ht'
  refine ⟨f+g,(norm_add_le _ _).trans (add_le_add hf hg),?_⟩
  have hq := (measurePreserving_add_right (volume : Measure Plane)
    (t • direction j)).quasiMeasurePreserving
  filter_upwards [he,he',Lp.coeFn_add f g,Lp.coeFn_add u v,hq.ae_eq (Lp.coeFn_add u v)]
    with x hx hy hz hw hw'
  change (u+v) (x+t • direction j) = u (x+t • direction j)+v (x+t • direction j) at hw'
  rw [hz,Pi.add_apply,hx,hy]
  simp only [increment,hw,hw',Pi.add_apply,Complex.real_smul]
  ring

end Helmholtz.Nontrapping.ShellGain
end
