import HourAConvolution
import Helmholtz.P1S5Fraction

/-!
L¹ and L² mapping properties of the low row. The complementary
projection is estimated with one scaled derivative. A quadratic
Fourier weight on the exterior controls both the value and every
first coordinate difference, uniformly in the increment.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open Helmholtz.HourD (direct_cyclic)
open MeasureTheory Filter FourierTransform LongChain
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph (scaled)
open Helmholtz.Nontrapping.AngularRows (ColumnBound)
open Helmholtz.Paper.SmoothRows (RowFamily)
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.P1S5Gain (wave_phase wave_growth)
open scoped ComplexConjugate SchwartzMap Real ContDiff

variable {r : RowFamily} {D h B M : ℝ} {K : 𝓢(Plane,ℂ)}

def column (r : RowFamily) (a : CircleL2) (x : Plane) := inner ℂ a (r x)

def FrequencyCut (K : 𝓢(Plane,ℂ)) (B : ℝ) : Prop :=
  (∀ ξ, ‖scaled 1 ξ‖ ≤ B → 𝓕 K ξ = 1) ∧ (∀ ξ, 2*B < ‖scaled 1 ξ‖ → 𝓕 K ξ = 0) ∧
    ∀ ξ, ‖1-𝓕 K ξ‖ ≤ 1

theorem frequency_cut_exists (hb : 0 < B) : ∃ K : 𝓢(Plane,ℂ), FrequencyCut K B := by
  obtain ⟨β,hβ⟩ := plateau_exists hb (show B < 2*B by linarith)
  let m := fun ξ => (β (scaled 1 ξ):ℂ)
  have hk : HasCompactSupport m := filter_compact (show flatCut β B from hβ) zero_lt_one
  have hc : ContDiff ℝ ∞ m :=
    Complex.ofRealCLM.contDiff.comp (hβ.1.comp ((contDiff_const (c := (2*π*1:ℝ))).smul (show ContDiff ℝ ∞ (id : Plane → Plane) from contDiff_id)))
  let K := hk.toSchwartzMap hc
  refine ⟨𝓕⁻ K,?_⟩
  rw [FrequencyCut,fourier_fourierInv_eq]
  change (∀ ξ, ‖scaled 1 ξ‖ ≤ B → m ξ = 1) ∧ (∀ ξ, 2*B < ‖scaled 1 ξ‖ → m ξ = 0) ∧
    ∀ ξ, ‖1-m ξ‖ ≤ 1
  refine ⟨fun ξ hξ => by simp [m,hβ.2.2.2.1 _ hξ],
    fun ξ hξ => by simp [m,hβ.2.2.2.2 _ hξ.le],?_⟩
  intro ξ
  obtain ⟨h₀,h₁⟩ := hβ.2.1 (scaled 1 ξ)
  unfold m
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_of_nonneg (sub_nonneg.mpr h₁)]
  exact sub_le_self _ h₀

theorem scaled_comp (h : ℝ) (ξ : Plane) : scaled 1 (h • ξ) = scaled h ξ := by
  unfold scaled
  rw [smul_smul,mul_one]

theorem column_l1 (hi : Integrable r) (a : CircleL2) : Integrable (column r a) := by
  refine (hi.norm.const_mul ‖a‖).mono' (aestronglyMeasurable_const.inner hi.aestronglyMeasurable) ?_
  exact Eventually.of_forall (fun _ => norm_inner_le_norm _ _)

theorem column_average (K : 𝓢(Plane,ℂ)) (h : ℝ) (hc : Continuous r) (hr : rowControl r D)
    (a : CircleL2) : column (average K h r) a = average K h (column r a) := by
  funext x
  have he := (innerSL ℂ a).integral_comp_comm (average_point K h hc hr.2 x)
  symm at he
  change inner ℂ a (average K h r x) = ∫ z, inner ℂ a (K z • r (x+(-h) • z)) at he
  simpa only [column,average,inner_smul_right,smul_eq_mul] using he

theorem l1_bounded (hi : Integrable r) (hb : ∀ x, ‖r x‖ ≤ D) : boundedRow r := by
  refine ⟨hi.aestronglyMeasurable,(hi.norm.mul_const D).mono_nonneg
    (hi.aestronglyMeasurable.norm.pow 2) (Eventually.of_forall fun _ => sq_nonneg _) ?_⟩
  filter_upwards with x
  rw [sq]
  exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)

theorem low_rows (hk : FrequencyCut K B) (hc : Continuous r) (hi : Integrable r)
    (hr : SmoothRows r h D) :
    LowRows (average K h r) h B ∧ SmoothRows (average K h r) h (size K*D) := by
  have hb := average_bound K h hr.1.2
  have hmem := l1_bounded (average_integrable K h hc hi) hb
  refine ⟨⟨hmem,?_⟩,⟨hmem,hb⟩,?_⟩
  · intro a
    change LowColumn (column (average K h r) a) h B
    have hf : Continuous (column r a) := continuous_const.inner hc
    rw [column_average K h hc hr.1 a]
    refine ⟨average_continuous K h hf
      (fun x => (norm_inner_le_norm a (r x)).trans
        (mul_le_mul_of_nonneg_left (hr.1.2 x) (norm_nonneg _))),
      average_integrable K h hf (column_l1 hi a),?_⟩
    intro ξ hξ
    rw [average_fourier K h hf (column_l1 hi a),hk.2.1 _ (by rw [scaled_comp]; exact hξ),zero_mul]
  · intro j t ht ht' x
    erw [average_increment K h hc hr.1.2]
    exact average_bound K h (hr.2 j t ht ht') x

def tail (B h : ℝ) (f : Plane → ℂ) (ξ : Plane) :=
  if B < ‖scaled h ξ‖ then ‖scaled h ξ‖^2*‖𝓕 f ξ‖ else 0

def LaplaceTail (r : RowFamily) (h B M : ℝ) :=
  ∀ a : CircleL2, Integrable (fun ξ => tail B h (column r a) ξ ^ 2) ∧
    (∫ ξ, tail B h (column r a) ξ ^ 2) ≤ M^2*‖a‖^2

theorem slope_bound (hh : 0 < h) {t : ℝ} (ht : 0 < t) (j : Fin 2) (ξ : Plane) :
    h*‖slope (Helmholtz.P1S5Kernel.phase j ξ) 0 t‖ ≤ ‖scaled h ξ‖ := by
  rw [slope_def_module,sub_zero,norm_smul,
    show Helmholtz.P1S5Kernel.phase j ξ 0 = 1 by simp [Helmholtz.P1S5Kernel.phase],← wave_phase,
    Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  have hx : |ξ j| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
  have hg := (wave_growth (t*ξ j)).trans (mul_le_mul_of_nonneg_left
    (by rw [abs_mul,abs_of_pos ht]; exact mul_le_mul_of_nonneg_left hx ht.le :
      |t*ξ j| ≤ t*‖ξ‖) (by positivity))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity)) hh.le).trans_eq ?_
  unfold scaled
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  field_simp <;> ring

theorem column_tail (hk : FrequencyCut K B) (hb : 1 < B)
    (hc : Continuous r) (hi : Integrable r) (hr : rowControl r D)
    (h : ℝ) (a : CircleL2) (ξ : Plane) :
    let f := column (r-average K h r) a
    ‖𝓕 f ξ‖ ≤ tail B h (column r a) ξ ∧ ‖scaled h ξ‖*‖𝓕 f ξ‖ ≤ tail B h (column r a) ξ := by
  have he : column (r-average K h r) a = column r a - column (average K h r) a := by
    funext x
    simp [column,inner_sub_right]
  have hf : Continuous (column r a) := continuous_const.inner hc
  have h₁ := column_l1 hi a
  have h₂ := average_integrable K h hf h₁
  have hs : 𝓕 (column (r-average K h r) a) ξ = (1-𝓕 K (h • ξ))*𝓕 (column r a) ξ := by
    rw [he,column_average K h hc hr a,← direct_cyclic,direct,Pi.sub_def]
    simp_rw [mul_sub]
    rw [integral_sub (direct_integrable h₁ ξ) (direct_integrable h₂ ξ)]
    change direct _ ξ - direct _ ξ = _
    rw [direct_cyclic,direct_cyclic,average_fourier K h hf h₁,sub_mul,one_mul]
  dsimp only
  rw [hs,norm_mul,tail]
  split_ifs with hξ
  · have h' := hb.trans hξ
    have h'' := hk.2.2 (h • ξ)
    constructor
    · exact mul_le_mul_of_nonneg_right (h''.trans (one_le_pow₀ h'.le)) (norm_nonneg _)
    · rw [← mul_assoc,sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h''.trans h'.le)
        (norm_nonneg _)) (norm_nonneg _)
  · simp [hk.1 (h • ξ) (by rw [scaled_comp]; exact le_of_not_gt hξ)]

end Helmholtz.Nontrapping.ShellGain.Elliptic
end
