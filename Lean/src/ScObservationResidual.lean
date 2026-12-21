import ScGramRelative
import ScSobolevDelta

/-!
Lemma 4.7, lines 1113–1123. Convert a physical angular
replacement on [a/h,b/h] to the spatial Gram estimate.
The cutoff χ occurs once in each measurement.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap
open Helmholtz.Nontrapping.EscapeGraph


def bandRoot (a b : ℝ) := Real.sqrt ((bandMeasure a b) univ).toReal

def angularCost (a b D J : ℝ) := Real.sqrt 2*D/a + bandRoot a b*D*J

def measuredCost (K a b D J : ℝ) := K/(4*Real.pi)*angularCost a b D J

variable {a b h K D J S : ℝ} {G : ℝ → TwoAngles} {χ e : ℝ → ℝ}
variable {M N : Signal →L[ℂ] BandData a b} {Y Z : BandData a b} {F : Signal}

theorem original_band (ha : 0 < a) (hh : 0 < h)
    (hw : Continuous χ) (hg : ContinuousOn G (Ioi 0)) (b : ℝ) :
    ∃ Y : BandData a b, ∀ᵐ E ∂bandMeasure a b,
      Y E = (χ E:ℂ) • G (Real.sqrt E/h) := by
  let g := fun E ↦ (χ E:ℂ) • G (lowerCut a h E)
  have ht : Continuous (lowerCut a h) := by unfold lowerCut; fun_prop
  have hc : Continuous g :=
    (Complex.continuous_ofReal.comp hw).smul
      (hg.comp_continuous ht (fun E ↦ lower_positive ha hh E))
  have hm : MemLp g 2 (bandMeasure a b) := by
    rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
    exact (hc.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  refine ⟨hm.toLp g,?_⟩
  have hE : ∀ᵐ E ∂bandMeasure a b, E ∈ Icc (a^2) (b^2) := ae_restrict_mem measurableSet_Icc
  filter_upwards [hm.coeFn_toLp,hE] with E he hi
  rw [he]
  simp only [g,lowerCut,max_eq_right hi.1]

theorem wave_range (ha : 0 < a) (hh : 0 < h) (hab : a ≤ b)
    {E : ℝ} (he : E ∈ Icc (a^2) (b^2)) :
    Real.sqrt E/h ∈ Icc (a/h) (b/h) := by
  have hu := Real.sqrt_le_sqrt he.1
  have hv := Real.sqrt_le_sqrt he.2
  rw [Real.sqrt_sq ha.le] at hu
  rw [Real.sqrt_sq (ha.le.trans hab)] at hv
  exact ⟨div_le_div_of_nonneg_right hu hh.le,div_le_div_of_nonneg_right hv hh.le⟩

theorem data_residual (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) (hd : 0 ≤ D)
    (hj : 0 ≤ J) (hs : 0 ≤ S)
    (hw : Continuous χ) (hc : ∀ E ∈ Icc (a^2) (b^2), |χ E| ≤ D)
    (hg : ContinuousOn G (Ioi 0))
    (hi : IntegrableOn (fun k ↦ e k ^ 2) (Icc (a/h) (b/h)))
    (he : ∀ k ∈ Icc (a/h) (b/h), k^(3/2:ℝ)*‖G k‖ ≤ |e k|)
    (hy : ∀ᵐ E ∂bandMeasure a b,
      ‖Z E - (χ E:ℂ) • G (Real.sqrt E/h)‖ ≤ D*(J*h^(3/2:ℝ)*S)) :
    ‖Z‖ ≤ angularCost a b D J*h^(3/2:ℝ)*(waveBand e a b h + S) := by
  obtain ⟨Y,hY⟩ := original_band ha hh hw hg b
  have ho := energy_data_bound ha hab hh hd hw hc hg hY e hi he
  have hr : ‖Z-Y‖ ≤ bandRoot a b*(D*(J*h^(3/2:ℝ)*S)) := by
    apply band_control (by positivity)
    filter_upwards [hy,hY,Lp.coeFn_sub Z Y] with E h₁ h₂ h₃
    rw [h₃,Pi.sub_apply,h₂]
    exact h₁
  have hb : 0 ≤ waveBand e a b h :=
    mul_nonneg (Real.sqrt_nonneg _) (band_nonneg _ _ _ _)
  have hp : 0 ≤ bandRoot a b := Real.sqrt_nonneg _
  refine (norm_le_norm_sub_add Z Y).trans ((add_le_add hr ho).trans ?_)
  let A := Real.sqrt 2 * D/a
  let B := bandRoot a b * D * J
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  calc
    _ = B*h^(3/2:ℝ)*S + A*h^(3/2:ℝ)*waveBand e a b h := by unfold A B; ring
    _ ≤ B*h^(3/2:ℝ)*(waveBand e a b h+S) +
          A*h^(3/2:ℝ)*(waveBand e a b h+S) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hb) (by positivity))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs) (by positivity))
    _ = _ := by unfold A B angularCost; ring


def projectBand (h : ℝ) (M : Signal →L[ℂ] BandData a b) :
    BandData a b →L[ℂ] Signal :=
  ((gramScale h:ℂ)⁻¹) • adjoint M

theorem project_gram (M N : Signal →L[ℂ] BandData a b) (h : ℝ) (F : Signal) :
    gramOperator h M N F = projectBand h M (N F) := rfl

set_option maxHeartbeats 800000 in
theorem project_norm (hh : 0 < h) (hm : ‖M‖ ≤ 4*Real.pi*h*K) (Z : BandData a b) :
    ‖projectBand h M Z‖ ≤ K/(4*Real.pi*h)*‖Z‖ := by
  rw [projectBand,ContinuousLinearMap.smul_apply,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (scale_pos hh)]
  have h := (adjoint M).le_opNorm Z
  rw [ContinuousLinearMap.adjoint.norm_map] at h
  refine (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))) (inv_nonneg.mpr
      (scale_pos hh).le)).trans_eq ?_
  unfold gramScale
  field_simp [Real.pi_ne_zero,hh.ne'] <;> ring

theorem measured_residual (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) (hd : 0 ≤ D)
    (hj : 0 ≤ J) (hs : 0 ≤ S) (hk : 0 ≤ K)
    (hm : ‖M‖ ≤ 4*Real.pi*h*K)
    (hw : Continuous χ) (hc : ∀ E ∈ Icc (a^2) (b^2), |χ E| ≤ D)
    (hg : ContinuousOn G (Ioi 0))
    (hi : IntegrableOn (fun k ↦ e k ^ 2) (Icc (a/h) (b/h)))
    (he : ∀ k ∈ Icc (a/h) (b/h), k^(3/2:ℝ)*‖G k‖ ≤ |e k|)
    (hy : ∀ᵐ E ∂bandMeasure a b,
      ‖Z E - (χ E:ℂ) • G (Real.sqrt E/h)‖ ≤ D*(J*h^(3/2:ℝ)*S)) :
    ‖projectBand h M Z‖ ≤
      measuredCost K a b D J*h^(1/2:ℝ)*(waveBand e a b h + S) := by
  have hb := data_residual ha hab hh hd hj hs hw hc hg hi he hy
  refine (project_norm hh hm Z).trans
    ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_)
  unfold measuredCost
  rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hh,Real.rpow_one]
  field_simp [hh.ne',Real.pi_ne_zero] <;> ring

#print axioms original_band
#print axioms wave_range
#print axioms data_residual
#print axioms project_gram
#print axioms project_norm
#print axioms measured_residual

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
