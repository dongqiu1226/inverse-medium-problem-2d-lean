import HourABandlimited

/-!
Return to the physical angular Hilbert space after estimating the
Fourier tail of each column. The spectral tail is used twice,
without summing any operator-norm bounds over the angular basis.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open MeasureTheory Filter FourierTransform
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph (scaled)
open Helmholtz.Paper.SmoothRows (RowFamily)
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.P1S5Kernel (direction)
open scoped SchwartzMap

variable {r s : RowFamily} {D h B M : ℝ} {K : 𝓢(Plane,ℂ)}

theorem fourier_energy {f : Plane → ℂ} (hi : Integrable f)
    (hf : Integrable (fun x => ‖f x‖^2)) :
    Integrable (fun ξ => ‖𝓕 f ξ‖^2) ∧
    (∫ x, ‖f x‖^2) = ∫ ξ, ‖𝓕 f ξ‖^2 := by
  have hmem := (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr hf
  let v : Signal := hmem.toLp f
  have hv : (v : Plane → ℂ) =ᵐ[volume] f := hmem.coeFn_toLp
  have hft : (𝓕 v : Signal) =ᵐ[volume] 𝓕 f := by
    filter_upwards [fourier_ae v (hi.congr hv.symm)] with ξ hξ
    exact hξ.trans (Real.fourier_congr_ae hv ξ)
  have he : (fun ξ => ‖(𝓕 v : Signal) ξ‖^2) =ᵐ[volume] fun ξ => ‖𝓕 f ξ‖^2 := by
    filter_upwards [hft] with ξ hξ
    rw [hξ]
  refine ⟨(Lp.memLp (𝓕 v : Signal)).norm.integrable_sq.congr he,?_⟩
  rw [← integral_congr_ae he,← signal_energy,Lp.norm_fourier_eq,signal_energy]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [hx]

theorem column_increment (h : ℝ) (j : Fin 2) (t : ℝ) (r : RowFamily) (a : CircleL2) :
    column (increment h j t r) a = increment h j t (column r a) := by
  funext x
  unfold column increment
  erw [← Complex.coe_smul,inner_smul_right,inner_sub_right,Complex.real_smul]

theorem increment_l1 (hi : Integrable r) (h : ℝ) (j : Fin 2) (t : ℝ) :
    Integrable (increment h j t r) :=
  ((hi.comp_add_right (t • direction j)).sub hi).smul (h*t⁻¹)

theorem high_rows (hk : FrequencyCut K B) (hb : 1 < B) (hh : 0 < h)
    (hc : Continuous r) (hi : Integrable r) (hr : SmoothRows r h D)
    (ht : LaplaceTail r h B M) : HighRows (r-average K h r) h M := by
  let u := r-average K h r
  have hu : boundedRow u := row_sub hr.1.1 (low_rows hk hc hi hr).1.1
  have hui : Integrable u := hi.sub (average_integrable K h hc hi)
  have test (w : RowFamily) (hw : boundedRow w) (hiw : Integrable w)
      (a : CircleL2) (hb : ∀ ξ, ‖𝓕 (column w a) ξ‖ ≤ tail B h (column r a) ξ) :
      Integrable (fun x => ‖inner ℂ a (w x)‖^2) ∧
        (∫ x, ‖inner ℂ a (w x)‖^2) ≤ M^2*‖a‖^2 := by
    obtain ⟨hi',he⟩ := fourier_energy (column_l1 hiw a) (column_integrable hw a)
    refine ⟨column_integrable hw a,he.trans_le ?_⟩
    exact (integral_mono hi' (ht a).1 (fun ξ => pow_le_pow_left₀
      (norm_nonneg _) (hb ξ) 2)).trans (ht a).2
  refine ⟨hu,fun a => test u hu hui a (fun ξ => (column_tail hk hb hc hi hr.1 h a ξ).1),?_⟩
  intro j t ht' _ a
  refine test (increment h j t u) (increment_boundedRow hu h j t) (increment_l1 hui h j t) a ?_
  intro ξ
  rw [column_increment,increment_fourier (column_l1 hui a),norm_smul,norm_mul,
    Real.norm_of_nonneg hh.le,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (slope_bound hh ht' j ξ) (norm_nonneg _)).trans
    (column_tail hk hb hc hi hr.1 h a ξ).2

theorem row_enlarge (hr : rowControl r D) (h : D ≤ M) : rowControl r M :=
  ⟨hr.1,fun x => (hr.2 x).trans h⟩

theorem smooth_enlarge (hr : SmoothRows r h D) (hd : D ≤ M) : SmoothRows r h M :=
  ⟨row_enlarge hr.1 hd,fun j t ht hu x => (hr.2 j t ht hu x).trans hd⟩

def rowPrice (K : 𝓢(Plane,ℂ)) (D : ℝ) := D + size K * D

theorem price_nn (K : 𝓢(Plane,ℂ)) (hd : 0 ≤ D) : 0 ≤ rowPrice K D :=
  add_nonneg hd (mul_nonneg (size_nn K) hd)

def LocalRow (γ : Plane → ℝ) (r : RowFamily) (h B D M : ℝ) : Prop :=
  rowControl r D ∧ Continuous (masked γ r) ∧ Integrable (masked γ r) ∧
  SmoothRows (masked γ r) h D ∧ LaplaceTail (masked γ r) h B M

theorem split {γ : Plane → ℝ} (hk : FrequencyCut K B) (hb : 1 < B) (hh : 0 < h)
    (hd : 0 ≤ D) (hr : LocalRow γ r h B D M) (hs : LocalRow γ s h B D M) :
    FieldSplit γ h B (rowPrice K D) M r s := by
  obtain ⟨hr,hcr,hir,hsr,htr⟩ := hr
  obtain ⟨hs,hcs,his,hss,hts⟩ := hs
  obtain ⟨h₁,h₂⟩ := low_rows hk hcr hir hsr
  obtain ⟨h₃,h₄⟩ := low_rows hk hcs his hss
  have he : D ≤ rowPrice K D := le_add_of_nonneg_right (mul_nonneg (size_nn K) hd)
  have he' : size K*D ≤ rowPrice K D := le_add_of_nonneg_left hd
  exact ⟨row_enlarge hr he,row_enlarge hs he,_,_,h₁,h₃,smooth_enlarge h₂ he',
    smooth_enlarge hss he,high_rows hk hb hh hcr hir hsr htr,high_rows hk hb hh hcs his hss hts,
    fun x => (h₄.1.2 x).trans he'⟩

end Helmholtz.Nontrapping.ShellGain.Elliptic
end
