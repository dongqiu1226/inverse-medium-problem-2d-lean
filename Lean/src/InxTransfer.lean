import InxVolume

/-!
Lemma 5.1, 1449–1452. Two independent media on the same finite
measure space, with support strictly interior to the source circle.
All k ≥ k₀, all errors D > 0, and no loss at zero contrast. The proof
uses the same corrected fields for the point and plane experiments.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration

variable {ν : Measure Plane} [IsFiniteMeasure ν]

theorem lifted_upper {v : Field ν} {M : EndField ν} (hv : Multiplies v M)
    {H : Profile} (d : Relations H) (h : Nicholson H) {q k R : ℝ}
    (hq : 0 ≤ q) (h₁ : q < 1) (hk : 0 < k) (hR : 0 < R)
    (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R) (hg : InteriorGraf H k R)
    (B : Response (Pair ν)) :
    let L := lift v M
    let p := L ∘ source d h h₁ hk hR hz
    k * areaEnergy (measurement B p p 1) ≤
      lowBound (lowConstant q R) *
      areaEnergy (measurement B (L ∘ outgoing ν k) (L ∘ incoming ν k) (farPrefactor k)) +
      genericError (probeCost ν ^ 2) q k R B := by
  obtain ⟨hp,ho,hi⟩ := lifted_expansions (v := v) (M := M) d h hq h₁ hk hR hz hg
  let a := pointMode (signedFactor H (k*R)) (lift v M ∘ columns ν hk.le)
  have hn := probe_pos ν
  have hd := column_nonneg q (k*R)
  have hρ := geometric_pos q
  have ht (i : ℤ) (hi : index q (k*R) < i.natAbs) :
      ‖a i‖ ≤ (probeCost ν * columnSize q (k*R)) * geometric q ^ i.natAbs := by
    rw [mul_assoc]
    exact (point_lifted_bound hv h hq h₁ hk hR hz i).trans
      (mul_le_mul_of_nonneg_left (source_tail _ _ _ hi) hn.le)
  have he := comparison_exponential B hp ho hi hk (signed_low h hq h₁ hk hR)
    (mul_nonneg hn.le hd) hρ.le (geometric_lt hq h₁).le ht
  refine he.trans (add_le_add le_rfl ?_)
  let Z := majorSum (columnSize q (k*R)) (geometric q) (index q (k*R))
  have ha : absSum a ≤ probeCost ν * Z := lifted_cost hv h hq h₁ hk hR hz
  have hb : 0 ≤ absSum a := tsum_nonneg (fun _ => norm_nonneg _)
  have hq' : quadraticSum a ≤ (probeCost ν * Z)^2 :=
    (abs_quadratic hp.2.1).trans (pow_le_pow_left₀ hb ha _)
  have hr : 0 ≤ responseBound B := sq_nonneg _
  have hc : 0 ≤ quadraticSum a := tsum_nonneg (fun _ => sq_nonneg _)
  calc
    _ ≤ k * responseBound B * (2 * (probeCost ν * Z)^2 *
        (probeCost ν * columnSize q (k*R) * geometric q ^ index q (k*R) *
          (probeCost ν * Z))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hq' (by norm_num))
        (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity) (by positivity)
    _ = _ := by unfold genericError Z; ring

theorem lifted_two_sided {H : Profile} (d : Relations H) (h : Nicholson H)
    {q R k₀ : ℝ} (hq : 0 ≤ q) (h₁ : q < 1) (hR : 0 < R) (hk₀ : 0 < k₀) :
    ∃ A : ℝ, 0 < A ∧ ∀ (k : ℝ) (h₀ : k₀ ≤ k), InteriorGraf H k R →
      ∀ (ν : Measure Plane) [IsFiniteMeasure ν] (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R)
        (a b : Field ν) (G U V S T : EndField ν) (common : ℝ → ℝ → ℂ),
      Reciprocal G → Multiplies a U → Multiplies b V →
      VolumeEquation k G U S → VolumeEquation k G V T →
      let p := source d h h₁ (hk₀.trans_le h₀) hR hz
      let F := pairData (farProbe k U S) (farProbe k V T)
      let P := pairData (pointProbe k U S p common) (pointProbe k V T p common)
      let B := pairResponse k (a-b) (U-V) S T
      arcError F^2 ≤ A * (k * boundaryErrorSq R P) ∧
      k * boundaryErrorSq R P ≤ R^2 * lowBound (lowConstant q R) * arcError F^2 +
        R^2 * genericError (probeCost ν ^ 2) q k R B := by
  obtain ⟨c,hc,hl⟩ := lower_all h (mul_pos hk₀ hR)
  refine ⟨reverseCost c,reverse_positive hc,?_⟩
  intro k h₀ hg ν _ hz a b G U V S T common hG hu hv hs ht
  have hk := hk₀.trans_le h₀
  let B := pairResponse k (a-b) (U-V) S T
  obtain ⟨hp,ho,hi⟩ := lifted_expansions (v := a-b) (M := U-V) d h hq h₁ hk hR hz hg
  have hl' (i : ℤ) : c ≤ k*R * ‖signedFactor H (k*R) i‖^2 := by
    rw [signed_norm]
    exact hl i.natAbs _ (mul_le_mul_of_nonneg_right h₀ hR.le)
  have hL := reverse_energy B hp ho hi hk hc hl'
  have hU := lifted_upper (diff_mult hu hv) d h hq h₁ hk hR hz hg B
  obtain ⟨he₁,he₂⟩ := probe_measurements hG hu hv hs ht (source d h h₁ hk hR hz) common
  dsimp only
  rw [boundary_scale hR.le,he₁,he₂]
  constructor
  · exact hL.trans_eq (by ring)
  · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hU (sq_nonneg R)).trans_eq ?_) <;> ring

/-- Uniform transfer for arbitrary bounded contrasts represented by
multipliers U,V. The common point field can be any function, because its
singularity cancels before integration. X controls ‖I+S‖, while Y is
a local L² → L∞ budget for T. Neither depends on the two media. -/
theorem transfer_volume {H : Profile} (d : Relations H) (h : Nicholson H)
    {q R k₀ : ℝ} (hq : 0 ≤ q) (h₁ : q < 1) (hR : 0 < R) (hk₀ : 0 < k₀)
    (ν : Measure Plane) [IsFiniteMeasure ν] (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R)
    (r s : ℕ) (X Y : ℝ) (hY : 0 ≤ Y) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ D : ℝ, 0 < D → ∃ E : ℝ, 0 < E ∧
      ∀ (k : ℝ) (h₀ : k₀ ≤ k), InteriorGraf H k R →
      ∀ (a b : Field ν) (G U V S T : EndField ν) (common : ℝ → ℝ → ℂ),
      Reciprocal G → Multiplies a U → Multiplies b V →
      VolumeEquation k G U S → VolumeEquation k G V T →
      ‖1+S‖ ≤ X*(1+k)^r → correctionBound T (Y*(1+k)^s) →
      let p := source d h h₁ (hk₀.trans_le h₀) hR hz
      let F := pairData (farProbe k U S) (farProbe k V T)
      let P := pairData (pointProbe k U S p common) (pointProbe k V T p common)
      c * arcError F ≤ Real.sqrt (k * boundaryErrorSq R P) ∧
      Real.sqrt (k * boundaryErrorSq R P) ≤ C * arcError F + E * k^(-D) * ‖a-b‖ := by
  obtain ⟨A,ha,hA⟩ := lifted_two_sided d h hq h₁ hR hk₀
  have hp := sub_pos.mpr (split_lt h₁)
  have hl : 0 < R^2 * lowBound (lowConstant q R) := by unfold lowBound lowConstant; positivity
  refine ⟨(Real.sqrt A)⁻¹,Real.sqrt (R^2 * lowBound (lowConstant q R)),
    by positivity,by positivity,?_⟩
  intro D hD
  let m := 2+r+s
  let Z := X*(1+Y)
  let W := probeCost ν ^ 2
  obtain ⟨M,hM,hm⟩ := tail_decay hq h₁ hR (2*m+4) hD.le
  have hb₀ := poly_nonneg hq h₁ hR k₀ Z W
  refine ⟨Real.sqrt (polyCost q R k₀ Z W * M + 1),by positivity,?_⟩
  intro k h₀ hg a b G U V S T common hG hu hv hs ht hx hy
  have hk := hk₀.trans_le h₀
  let F := pairData (farProbe k U S) (farProbe k V T)
  let B := pairResponse k (a-b) (U-V) S T
  obtain ⟨hL,hU⟩ := hA k h₀ hg ν hz a b G U V S T common hG hu hv hs ht
  have hn : 0 ≤ arcError F := Real.sqrt_nonneg _
  have hΔ := norm_nonneg (a-b)
  dsimp only
  constructor
  · have hw := Real.sqrt_le_sqrt hL
    rw [Real.sqrt_sq hn,Real.sqrt_mul ha.le] at hw
    rw [inv_mul_eq_div,div_le_iff₀ (Real.sqrt_pos.mpr ha),mul_comm]
    exact hw
  · have hb : ‖B‖ ≤ Z*(1+k)^m*‖a-b‖ :=
      response_poly hk (diff_mult hu hv) hx hY hy
    have he : R^2 * genericError W q k R B ≤
        (polyCost q R k₀ Z W * M + 1) * (k^(-D))^2 * ‖a-b‖^2 := by
      refine (generic_bound hq h₁ hR hk₀ m h₀ (sq_nonneg (probeCost ν)) le_rfl hb).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      refine (mul_le_mul_of_nonneg_left (hm k hk) hb₀).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hw := Real.sqrt_le_sqrt (hU.trans (add_le_add le_rfl he))
    refine hw.trans ((wide_sqrt_add_le _ _).trans ?_)
    rw [Real.sqrt_mul hl.le,Real.sqrt_sq hn,
      Real.sqrt_mul (by positivity : 0 ≤ (polyCost q R k₀ Z W * M + 1) * (k^(-D))^2),
      Real.sqrt_mul (by positivity : 0 ≤ polyCost q R k₀ Z W * M + 1),Real.sqrt_sq hΔ,Real.sqrt_sq (Real.rpow_nonneg hk.le _)]

/-- Paper geometry on B₁, all R > 1. The cutoff is exactly
⌊a k⌋ for a = (3R+1)/4, which lies strictly between 1 and R. -/
theorem unit_geometry {R : ℝ} (hr : 1 < R)
    (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) :
    0 ≤ R⁻¹ ∧ R⁻¹ < 1 ∧ (∀ᵐ z ∂ν, ‖z‖ ≤ R⁻¹*R) ∧
    1 < splitRatio R⁻¹ * R ∧ splitRatio R⁻¹ * R < R ∧
    ∀ k : ℝ, index R⁻¹ (k*R) = ⌊((3*R+1)/4) * k⌋₊ := by
  have hp := zero_lt_one.trans hr
  have he : splitRatio R⁻¹ * R = (3*R+1)/4 := by
    unfold splitRatio buffer
    field_simp <;> ring
  refine ⟨by positivity,inv_lt_one_of_one_lt₀ hr,?_,by linarith,by linarith,?_⟩
  · rw [inv_mul_cancel₀ hp.ne']
    exact hν
  · intro k
    rw [index,← he]
    congr 1
    ring

#print axioms lifted_upper
#print axioms lifted_two_sided
#print axioms transfer_volume
#print axioms unit_geometry

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
