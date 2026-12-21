import FinishDLongModulus

/-! From ball tests to a pointwise comparison with the uncut
Schwartz kernel. The test mask equals one on a slightly larger disk
than the support of the prescribed multiplier. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early
open Set Filter MeasureTheory Metric
open scoped Topology Real InnerProduct ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap (trim)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Actual (Pure core twist tau)
open Helmholtz.P1S4Local (core_input_modulus paired_input_modulus)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.Interfaces (Smoothing)

variable {S T h r C D : ℝ} {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ}
    {l : Plane → ℝ} {b L : Symbol}

open Helmholtz.P1S4Mean (test unitArea unit_pos area_pos norm_test deviation) in
theorem Tested.point {F : Plane → ℂ} (hh : 0 < h) (hu : h ≤ 1) (hr : 0 < r)
    (hD : 0 < D) (ht : Tested F (h^2*(D*r^3))) (y : Plane)
    (hv : ∀ z ∈ closedBall y (h*r^2), ‖F y - F z‖ ≤ C*r) :
    ‖F y‖ ≤ (C+D/Real.sqrt unitArea)*r := by
  let d := h*r^2
  let A := P1S4Mean.area d
  have hd : 0 < d := by unfold d; positivity
  have ha : 0 < A := area_pos hd
  have he : (fun z => F z * test y d z) =ᵐ[volume] (closedBall y d).indicator F := by
    filter_upwards [P1S4Mean.value y d] with z hz
    by_cases hs : z ∈ closedBall y d <;> simp [hz,hs]
  have hi : IntegrableOn F (closedBall y d) :=
    (integrable_indicator_iff measurableSet_closedBall).mp ((ht _).1.congr he)
  have hm : ‖A • F y - ∫ z in closedBall y d, F z‖ ≤ C*r*A :=
    deviation hd hi ((ae_restrict_mem measurableSet_closedBall).mono hv)
  have hb : ‖∫ z in closedBall y d, F z‖ ≤ D/Real.sqrt unitArea*r*A := by
    rw [← integral_indicator measurableSet_closedBall,← integral_congr_ae he]
    refine (ht _).2.trans ?_
    rw [norm_test y hd]
    have hp := unit_pos
    unfold A P1S4Mean.area
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hd.le]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sq_le hh.le hu) (by positivity : 0 ≤ D*r^3))
      (by positivity : 0 ≤ d * Real.sqrt unitArea)) ?_
    unfold d
    apply le_of_eq
    have hs : D/Real.sqrt unitArea*unitArea = D*Real.sqrt unitArea := by
      rw [div_mul_eq_mul_div,div_eq_iff (Real.sqrt_pos.2 hp).ne',
        mul_assoc D,← sq,Real.sq_sqrt hp.le]
    calc
      _ = h^2*r^5*(D*Real.sqrt unitArea) := by ring
      _ = _ := by rw [← hs]; ring
  have hn := (norm_le_norm_sub_add _ _).trans (add_le_add hm hb)
  rw [norm_smul,Real.norm_of_nonneg ha.le,mul_comm A] at hn
  refine le_of_mul_le_mul_right ?_ ha
  exact hn.trans_eq (by ring)

theorem paired_mask_eq (hl : ContDiff ℝ ∞ l) (hL : Pure L) (hh : 0 < h)
    (m : ℝ → Plane → ℝ) (b : Symbol) (χ σ : ℝ → ℝ) (x y : Plane) (t : ℝ) :
    Helmholtz.P1S4Actual.paired m b (trim l L) χ σ h x y t = Helmholtz.P1S4Actual.paired m b L χ σ h x y t * (l y:ℂ) := by
  rw [Helmholtz.P1S4Actual.paired,Helmholtz.P1S4Actual.paired,Late.trim_row hl hL hh,map_smul,inner_smul_right]
  ring

theorem input_point_gain (hm : Smoothing m) (H : Profile χ)
    (hb : Pure b) (hL : Pure L) (hs : ∀ x ∈ footprint b, ‖x‖+1 ≤ S)
    (hl : plateau l (21/16) (23/16)) (hw : Broad m χ T S L) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (σ : ℝ → ℝ) (t : ℝ),
      |h*tau (σ t)| ≤ T → ∀ x y,
      ‖restrictedRow m b χ l σ h x y t - pairedRow m b L χ l σ h x y t‖ ≤ D*h^k := by
  obtain ⟨p,hp⟩ := plateau_exists (by norm_num : (0:ℝ)<3/2) (by norm_num : (3:ℝ)/2<2)
  obtain ⟨A,hA,ha⟩ := core_input_modulus hm H hb
  obtain ⟨B,hB,hb'⟩ := paired_input_modulus m H hb hL
  obtain ⟨D,hD,hd⟩ := row_gain hm H hb hL hs hp hw (k*3)
  have hu := P1S4Mean.unit_pos
  let C := (A+B)+D/Real.sqrt P1S4Mean.unitArea
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,ha,hd,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1/16))]
    with h hh ha' hd' hs' σ t ht x y
  have hpos : 0 < h := hh
  have hsmall : h < 1/16 := hs'
  have hone : h ≤ 1 := by linarith
  have hpow : h^k ≤ 1 := pow_le_one₀ hpos.le hone
  rw [restrictedRow,twist,pairedRow,paired_mask_eq hl.1 hL hpos,← sub_mul,mul_comm _ (l y:ℂ)]
  by_cases hy : 23/16 ≤ ‖y‖
  · rw [hl.2.2.2.2 y hy,Complex.ofReal_zero,zero_mul,norm_zero]
    positivity
  let F := fun z => twist σ (fun p' => (p p':ℂ)) (core m b χ) h x z t -
    Helmholtz.P1S4Actual.paired m b (trim p L) χ σ h x z t
  have he (z : Plane) (hz : ‖z‖ ≤ 3/2) :
      F z = core m b χ h x z (σ t) - Helmholtz.P1S4Actual.paired m b L χ σ h x z t := by
    unfold F
    rw [twist,paired_mask_eq hp.1 hL hpos,hp.2.2.2.1 z hz,Complex.ofReal_one,mul_one,mul_one]
  have h₀ : ‖y‖ ≤ 3/2 := by linarith [lt_of_not_ge hy]
  have ht' : Tested F (h^2*(D*(h^k)^3)) := by
    rw [← pow_mul]
    exact hd' σ t ht x
  refine (Late.mask_norm_order hl y _).trans ?_
  rw [← he y h₀]
  apply Tested.point (C:=A+B) hpos hone (pow_pos hpos k) hD ht'
  intro z hz
  have hzy := mem_closedBall.mp hz
  have hz' : ‖z‖ ≤ 3/2 := by
    have hd₀ : h*(h^k)^2 ≤ h := mul_le_of_le_one_right hpos.le
      (pow_le_one₀ (by positivity) hpow)
    have hn := norm_sub_norm_le z y
    rw [← dist_eq_norm] at hn
    linarith [lt_of_not_ge hy]
  have hyz : dist y z ≤ h*(h^k)^2 := by rw [dist_comm]; exact hzy
  rw [he y h₀,he z hz',sub_sub_sub_comm,add_mul]
  exact (norm_sub_le _ _).trans
    (add_le_add (ha' x y z (σ t) _ (pow_pos hpos k) hpow hyz)
      (hb' h hpos hone σ x y z t _ (pow_pos hpos k) hpow hyz))

end Helmholtz.Nontrapping.ShellGain.Early
end
