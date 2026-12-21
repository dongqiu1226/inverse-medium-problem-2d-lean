import CoStationaryRows

/-! Paper 1856–1860. Use the requested real test function on the entire
plane. Only its restriction to the disk enters the pairing. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal ComplexConjugate
namespace Helmholtz.Paper.Stationary
open Helmholtz.Concentration
open Helmholtz.Concentration.LocalResolvent (rowCap absForm absolute_estimate)
open Helmholtz.Paper.Schur

variable {R D : ℝ} {W E : PairX → ℝ}

theorem bounded_rows (hw : Measurable W) (hp : ∀ q, 0 ≤ W q) (hd : 0 ≤ D)
    (hc : rowCap (interior R) W D) (hm : Measurable E) (he : dominated R E W)
    (g : Scalar) (v : TestL2) (M : ℝ) (hg : Continuous g) (hs : HasCompactSupport g)
    (hv : ∀ᵐ x ∂(volume : Measure Plane), |v x| ≤ M) :
    finiteForm R E g v ∧ |pairing (interior R) E g v| ≤ D*M*(∫ x, |g x|) := by
  have hM : 0 ≤ M := by
    obtain ⟨x,hx⟩ := hv.exists
    exact (abs_nonneg _).trans hx
  have hgi : Integrable (fun x ↦ |g x|) := (hg.integrable_of_hasCompactSupport hs).abs
  have hv' : ∀ᵐ q : PairX ∂(interior R).prod (interior R), |v q.2| ≤ M := by
    apply (Measure.ae_prod_iff_ae_ae _).mpr
    · exact Eventually.of_forall fun _ ↦ ae_restrict_of_ae hv
    exact measurableSet_le ((Lp.stronglyMeasurable v).measurable.comp measurable_snd).abs
      measurable_const
  obtain ⟨hi,hb⟩ := positive_row_integral (R:=R) (f:=fun x ↦ M * |g x|)
    (measurable_const.mul hg.measurable.abs) (hgi.const_mul M).restrict
    (fun x ↦ mul_nonneg hM (abs_nonneg _)) hw hp hc
  have hs' : ∀ᵐ q ∂(interior R).prod (interior R),
      |g q.1 * v q.2| * |E q| ≤ M * |g q.1| * W q := by
    filter_upwards [he.ae,hv'] with q h₁ h₂
    rw [abs_mul,mul_comm M]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)) h₁
      (abs_nonneg _) (mul_nonneg (abs_nonneg _) hM)
  obtain ⟨ht,hu⟩ := form_major hm hg.measurable (Lp.stronglyMeasurable v).measurable hi hs'
  refine ⟨ht,(hu.trans hb).trans ?_⟩
  rw [integral_const_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hgi (Eventually.of_forall fun x ↦ abs_nonneg _))
    (mul_nonneg hd hM)

theorem stationary_riesz {R A : ℝ} (hr : 1 < R) (ha : 0 ≤ A)
    {E : PairX → ℝ} (hm : Measurable E) (he : dominated R E (fun q ↦ A/gapRadius q))
    {g : Scalar} (hg : Continuous g) (hs : HasCompactSupport g) :
    finiteForm R E g g ∧ |pairing (interior R) E g g| ≤ A*riesz R g := by
  obtain ⟨C,hC,h⟩ := radial_schur hr
  let W := fun q : PairX ↦ (gapRadius q)⁻¹
  have hp (q : PairX) : 0 ≤ W q := inv_nonneg.mpr (gap_nonneg q)
  have hc : rowCap (interior R) W C := by
    filter_upwards [disk_ae R] with x hx
    exact (h 1 le_rfl x hx).2.2
  have hswap (q : PairX) : W q.swap = W q := by
    simp only [W,gapRadius,Prod.fst_swap,Prod.snd_swap,norm_sub_rev q.2 q.1]
  have hi : Integrable (fun x ↦ g x ^ 2) := by
    apply (hg.pow 2).integrable_of_hasCompactSupport
    apply IsCompact.of_isClosed_subset hs (isClosed_tsupport _)
    apply closure_mono
    intro x hx hz
    exact hx (by simp [show g x = 0 from hz])
  have hb := (real_square_rows (W:=W) gap_measurable.inv hp hC.le hc hswap
    hg.measurable hi).1
  have hd : ∀ᵐ q ∂(interior R).prod (interior R),
      |g q.1*g q.2| * |E q| ≤ A * (|g q.1*g q.2| * W q) := by
    filter_upwards [he.ae] with q hq
    rw [div_eq_mul_inv] at hq
    rw [mul_left_comm A]
    exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
  obtain ⟨ht,hu⟩ := form_major hm hg.measurable hg.measurable (hb.const_mul A) hd
  rw [integral_const_mul] at hu
  exact ⟨ht,by simpa only [riesz,div_eq_mul_inv,W] using hu⟩

#print axioms bounded_rows
#print axioms stationary_riesz
end Helmholtz.Paper.Stationary
end
