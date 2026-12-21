import GeStationaryNear

/-!
Lemma 5.7, lines 1891–1904 and 1911. Classification C.
One majorant for the errors. For the test probe on both sides the
full kernel is dominated by the Riesz kernel, uniformly for k ≥ 1.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

variable {ι : Type} [Fintype ι] {χ : Cuts ι} {Ω : ι → Set ℝ}
  {F : Optics} {R c k A L C : ℝ}

theorem error_majorant (h : F.Regular R A) (hw : PeriodicOptics F R L)
    (hχ : ArcCover χ Ω L A) (hg : Geometry F R c)
    (hk : 1 ≤ k) (hC : 0 ≤ C) (hf : FinitePhase F Ω R L k (ampCost A) C)
    (σ τ : Bool) :
    dominated R (deviation F R L k χ σ τ)
      (fun q ↦ uniformError (Fintype.card ι) L A c C*Schur.err k (gapRadius q)) := by
  intro q hx hz hn
  have hq : Distinct R q := ⟨hx,hz,hn⟩
  let N := Fintype.card ι
  have h₁ : 0 ≤ (N:ℝ)*C := by positivity
  have h₂ := crude_nonneg N L A
  have h₃ := leadingBudget_pos hg.1
  have h₄ := hq.gap
  have h₅ := zero_lt_one.trans_le hk
  by_cases ht : 1 ≤ k*gapRadius q
  · apply (far_bound h hw hχ hg hk hf hq ht σ τ).trans
    exact mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right h₃.le))
      (Schur.err_nonneg h₅.le h₄.le)
  rw [deviation]
  apply (abs_sub _ _).trans
  refine (add_le_add (crude_bound h hχ hk σ τ q) (model_bound hg hq σ τ)).trans ?_
  change crude N L A*k + leadingBudget c/gapRadius q ≤ uniformError N L A c C*_
  rw [Schur.err,if_neg ht,div_eq_mul_inv,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left h₁).trans (le_add_of_nonneg_right h₃.le)) h₅.le)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg h₁ h₂))
      (inv_pos.mpr h₄).le)

theorem radial_riesz {r : ℝ} (hk : 1 ≤ k) (hr : 0 < r) :
    Schur.err k r ≤ 3/r := by
  have hp := zero_lt_one.trans_le hk
  have hi : 0 < r⁻¹ := by positivity
  rw [Schur.err]
  split_ifs with h
  · have hl : Schur.loss (k*r) (r*Real.sqrt (k*r)) ≤ 2 := by
      have h₀ : (k*r)^(-(1/4:ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
      let s := r*Real.sqrt (k*r)
      have hs : 0 < s := by unfold s; positivity
      have hm : min (s^(1/3:ℝ)) (s^(-(1/3:ℝ))) ≤ 1 := by
        rcases le_total s 1 with he|he
        · exact (min_le_left _ _).trans (Real.rpow_le_one hs.le he (by norm_num))
        · exact (min_le_right _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos he (by norm_num))
      unfold Schur.loss
      exact (add_le_add h₀ hm).trans_eq (by norm_num)
    have hj : (k*r)⁻¹ ≤ r⁻¹ :=
      (inv_le_inv₀ (by positivity) hr).mpr (le_mul_of_one_le_left hr.le hk)
    have hh : k*((k*r)^2)⁻¹ ≤ r⁻¹ := by
      field_simp
      <;> nlinarith
    rw [div_eq_mul_inv]
    linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ k*((k*r)^2)⁻¹)]
  · have hh : k < r⁻¹ := by
      rw [← one_div, lt_div_iff₀ hr]
      exact lt_of_not_ge h
    rw [div_eq_mul_inv]
    linarith

def rieszBudget (N : ℕ) (L A c C : ℝ) := uniformError N L A c C*3 + leadingBudget c

theorem kernel_riesz (h : F.Regular R A) (hw : PeriodicOptics F R L)
    (hχ : ArcCover χ Ω L A) (hg : Geometry F R c)
    (hk : 1 ≤ k) (hC : 0 ≤ C) (hf : FinitePhase F Ω R L k (ampCost A) C)
    (σ τ : Bool) :
    dominated R (physicalKernel F R L k χ σ τ)
      (fun q ↦ rieszBudget (Fintype.card ι) L A c C/gapRadius q) := by
  intro q hx hz hn
  have hq : Distinct R q := ⟨hx,hz,hn⟩
  have he := error_majorant h hw hχ hg hk hC hf σ τ q hx hz hn
  have ht := he.trans (mul_le_mul_of_nonneg_left (radial_riesz hk hq.gap)
    (error_pos _ _ _ hg.1 hC).le)
  have hv : physicalKernel F R L k χ σ τ q =
      deviation F R L k χ σ τ q + model F σ τ q := (sub_add_cancel _ _).symm
  rw [hv]
  exact (abs_add_le _ _).trans ((add_le_add ht (model_bound hg hq σ τ)).trans_eq
    (by unfold rieszBudget; ring))

#print axioms error_majorant
#print axioms radial_riesz
#print axioms kernel_riesz
end Helmholtz.Paper.Stationary
end
