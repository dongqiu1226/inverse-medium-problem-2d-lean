import InxAdjoint

/-!
Paper 1451–1459. Convert the two angular energies to the actual
surface normalization. The bounded correction budget is derived on
B₁. Both conclusions use the same far field at every k, not separate
error functions for the bilinear and the sesquilinear estimate.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration

variable {ν : Measure Plane} [IsFiniteMeasure ν]

theorem star_energy_upper {H : Profile} (d : Relations H) (h : Nicholson H)
    {q k R : ℝ} (hq : 0 ≤ q) (h₁ : q < 1) (hk : 0 < k) (hR : 0 < R)
    (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R) (hg : InteriorGraf H k R)
    {a b : Field ν} {G U V S T : EndField ν} (hG : Reciprocal G) (hj : FreeFlux k G)
    (hu : Multiplies a U) (hv : Multiplies b V) (ha : barField a = a)
    (hs : VolumeEquation k G U S) (ht : VolumeEquation k G V T) :
    let p := source d h h₁ hk hR hz
    let B := pairResponse k (a-b) (U-V) (reflected S) T
    let F := pairData (farProbe k U S) (farProbe k V T)
    k^3 * starEnergy k R (U-V) S T p ≤
      R^2 * lowBound (lowConstant q R) * arcError F^2 +
      R^2 * genericError (probeCost ν ^ 2) q k R B := by
  have hM := diff_mult hu hv
  let B := pairResponse k (a-b) (U-V) (reflected S) T
  let p := source d h h₁ hk hR hz
  have he := lifted_upper hM d h hq h₁ hk hR hz hg B
  have hr := reflected_far (T := T) hk hz hG hj hu ha hs hM (farPrefactor k)
  have hf := (probe_measurements hG hu hv hs ht p (fun _ _ => 0)).1
  have hx := star_energy d h hq h₁ hk hR hz hg hM S T
  dsimp only [B] at he hr hx ⊢
  rw [hr,← hf] at he
  rw [show k^3 = k*k^2 by ring,mul_assoc,hx]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left he (sq_nonneg R)).trans_eq ?_) <;> ring

theorem half_three {k : ℝ} (hk : 0 < k) :
    (k^((3:ℝ)/2))^2 = k^3 := by
  rw [← Real.rpow_mul_natCast hk.le]
  norm_num

theorem lower_weight {k k₀ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k) :
    k^(-(3:ℝ)/2) ≤ k₀^(-(3:ℝ)/2) :=
  Real.rpow_le_rpow_of_nonpos hk₀ hk (by norm_num)

theorem star_sqrt {k₀ k C M e Δ D Q : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (he : 0 ≤ e) (hΔ : 0 ≤ Δ)
    (h : k^3 * Q ≤ C * e^2 + M * (k^(-D))^2 * Δ^2) :
    Real.sqrt Q ≤ Real.sqrt C * k^(-(3:ℝ)/2) * e +
      (Real.sqrt M * k₀^(-(3:ℝ)/2)) * k^(-D) * Δ := by
  have hp := hk₀.trans_le hk
  have hu := (Real.sqrt_le_sqrt h).trans (wide_sqrt_add_le _ _)
  rw [Real.sqrt_mul (pow_nonneg hp.le 3),← half_three hp,
    Real.sqrt_sq (Real.rpow_nonneg hp.le _),Real.sqrt_mul hc,Real.sqrt_sq he,
    Real.sqrt_mul (by positivity),Real.sqrt_mul hm,Real.sqrt_sq hΔ,
    Real.sqrt_sq (Real.rpow_nonneg hp.le _)] at hu
  have hi : k^(-(3:ℝ)/2) = (k^((3:ℝ)/2))⁻¹ := by rw [neg_div,Real.rpow_neg hp.le]
  calc
    _ ≤ k^(-(3:ℝ)/2) * (Real.sqrt C * e + Real.sqrt M * k^(-D) * Δ) := by
      rw [hi,inv_mul_eq_div,le_div_iff₀ (Real.rpow_pos_of_pos hp _),mul_comm]
      exact hu
    _ = Real.sqrt C * k^(-(3:ℝ)/2) * e +
        (Real.sqrt M * k^(-(3:ℝ)/2)) * k^(-D) * Δ := by ring
    _ ≤ _ := by
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hΔ)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (lower_weight hk₀ hk)
        (Real.sqrt_nonneg _)) (Real.rpow_nonneg hp.le _)

theorem star_uniform {H : Profile} (d : Relations H) (h : Nicholson H)
    {q R k₀ : ℝ} (hq : 0 ≤ q) (h₁ : q < 1) (hR : 0 < R) (hk₀ : 0 < k₀)
    (ν : Measure Plane) [IsFiniteMeasure ν] (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R)
    (r s : ℕ) (X Y : ℝ) (hY : 0 ≤ Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 < D → ∃ E : ℝ, 0 < E ∧
      ∀ (k : ℝ) (h₀ : k₀ ≤ k), InteriorGraf H k R →
      ∀ (a b : Field ν) (G U V S T : EndField ν),
      Reciprocal G → FreeFlux k G → Multiplies a U → Multiplies b V → barField a = a →
      VolumeEquation k G U S → VolumeEquation k G V T →
      ‖1+S‖ ≤ X*(1+k)^r → correctionBound T (Y*(1+k)^s) →
      let p := source d h h₁ (hk₀.trans_le h₀) hR hz
      let F := pairData (farProbe k U S) (farProbe k V T)
      Real.sqrt (starEnergy k R (U-V) S T p) ≤
        C * k^(-(3:ℝ)/2) * arcError F + E * k^(-D) * ‖a-b‖ := by
  have hp := sub_pos.mpr (split_lt h₁)
  have hl : 0 < R^2 * lowBound (lowConstant q R) := by unfold lowBound lowConstant; positivity
  refine ⟨Real.sqrt (R^2 * lowBound (lowConstant q R)),by positivity,?_⟩
  intro D hD
  let m := 2+r+s
  let Z := X*(1+Y)
  let W := probeCost ν ^ 2
  obtain ⟨M,hM,hm⟩ := tail_decay hq h₁ hR (2*m+4) hD.le
  have hb₀ := poly_nonneg hq h₁ hR k₀ Z W
  refine ⟨Real.sqrt (polyCost q R k₀ Z W * M + 1) * k₀^(-(3:ℝ)/2),by positivity,?_⟩
  intro k h₀ hg a b G U V S T hG hj hu hv ha hs ht hx hy
  have hk := hk₀.trans_le h₀
  have he := star_energy_upper d h hq h₁ hk hR hz hg hG hj hu hv ha hs ht
  let B := pairResponse k (a-b) (U-V) (reflected S) T
  have hb : ‖B‖ ≤ Z*(1+k)^m*‖a-b‖ :=
    response_poly hk (diff_mult hu hv) ((reflected_norm S).trans hx) hY hy
  dsimp only
  refine star_sqrt hk₀ h₀ hl.le (by positivity) (Real.sqrt_nonneg _) (norm_nonneg _)
    (he.trans (add_le_add le_rfl ?_))
  refine (generic_bound hq h₁ hR hk₀ m h₀ (sq_nonneg (probeCost ν)) le_rfl hb).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (hm k hk) hb₀).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem full_geometry {R : ℝ} (hR : 1 < R) :
    ∀ᵐ z ∂unitDisk, ‖z‖ ≤ R⁻¹*R := (unit_geometry hR unit_ae).2.2.1

/-- Unit-disk version of both inequalities. Only the local resolvent
estimate of TeX 437, with the same constant for both media, is needed
for the correction budgets. The normalization of the right-hand side
is the unweighted arc measure of TeX 165. -/
theorem transfer_and_star {H : Profile} (d : Relations H) (h : Nicholson H)
    (hRe : ∀ t : ℝ, 0 < t → (H 0 t).re = (bessel 0 t).re)
    {R k₀ C₀ M : ℝ} (hb : 1 < R) (hk₀ : 0 < k₀) (hc : 0 ≤ C₀) (hm : 0 ≤ M) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ D : ℝ, 0 < D → ∃ E : ℝ, 0 < E ∧
      ∀ (k : ℝ) (h₀ : k₀ ≤ k), InteriorGraf H k R →
      ∀ (a b : Field unitDisk) (G U V S T : EndField unitDisk) (common : ℝ → ℝ → ℂ),
      FreeGreen H k G → Multiplies a U → Multiplies b V → barField a = a →
      VolumeEquation k G U S → VolumeEquation k G V T →
      ‖U‖ ≤ M → ‖V‖ ≤ M → ‖full G S‖ ≤ C₀/k → ‖full G T‖ ≤ C₀/k →
      let p := source d h (inv_lt_one_of_one_lt₀ hb) (hk₀.trans_le h₀)
        (zero_lt_one.trans hb) (full_geometry hb)
      let F := pairData (farProbe k U S) (farProbe k V T)
      let P := pairData (pointProbe k U S p common) (pointProbe k V T p common)
      c * arcError F ≤ Real.sqrt (k * boundaryErrorSq R P) ∧
      Real.sqrt (k * boundaryErrorSq R P) ≤ C * arcError F + E * k^(-D) * ‖a-b‖ ∧
      Real.sqrt (starEnergy k R (U-V) S T p) ≤
        C * k^(-(3:ℝ)/2) * arcError F + E * k^(-D) * ‖a-b‖ := by
  have hR := zero_lt_one.trans hb
  have hq := (inv_pos.mpr hR).le
  have h₁ := inv_lt_one_of_one_lt₀ hb
  have hY := regularity_nonneg hc hm
  obtain ⟨c,C,hc',hC,h₁'⟩ := transfer_volume d h hq h₁ hR hk₀ unitDisk
    (full_geometry hb) 1 3 (1+C₀*M) _ hY
  obtain ⟨A,hA,h₂'⟩ := star_uniform d h hq h₁ hR hk₀ unitDisk
    (full_geometry hb) 1 3 (1+C₀*M) _ hY
  refine ⟨c,max C A,hc',hC.trans_le (le_max_left _ _),?_⟩
  intro D hD
  obtain ⟨E,hE,hE'⟩ := h₁' D hD
  obtain ⟨Z,hZ,hZ'⟩ := h₂' D hD
  refine ⟨max E Z,hE.trans_le (le_max_left _ _),?_⟩
  intro k h₀ hg a b G U V S T common hG hu hv ha hs ht hU hV hS hT
  have hk := hk₀.trans_le h₀
  have hr := kernel_reciprocal d h hk hG
  have hx := total_budget hk hc hm hr (symmetric_multiplier hu) hs hU hS
  have hy := correction_uniform d h hk hc hm hG (symmetric_multiplier hv) ht hV hT
  obtain ⟨h₃,h₄⟩ := hE' k h₀ hg a b G U V S T common hr hu hv hs ht hx hy
  have h₅ := hZ' k h₀ hg a b G U V S T hr (unit_flux d h hRe hk hG) hu hv ha hs ht hx hy
  have he : 0 ≤ arcError (pairData (farProbe k U S) (farProbe k V T)) := Real.sqrt_nonneg _
  refine ⟨h₃,h₄.trans (add_le_add ?_ ?_),h₅.trans (add_le_add ?_ ?_)⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) he
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hk.le _)) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hk.le _)) he
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hk.le _)) (norm_nonneg _)

#print axioms star_energy_upper
#print axioms half_three
#print axioms lower_weight
#print axioms star_sqrt
#print axioms star_uniform
#print axioms full_geometry
#print axioms transfer_and_star

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
