import InxIncidence
import ReverseProjection

/-!
Paper 1447–1473, Lemma 5.1. Point and plane probes on identical spatial
data, including the same normalization at positive and negative orders.
Scalar Graf is stated only on the strict interior of the source circle.
The two responses can be unrelated, except for each medium using the same
response for the two kinds of probe. The norm of the difference is retained
because the superalgebraic error must vanish on equal media.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration

/-- Scalar cylindrical addition formula on the real axis.
The field H must be the outgoing Hankel profile. No norm, truncation
or conclusion about media is included. Citation details await audit. -/
def InteriorGraf (H : Profile) (k R : ℝ) : Prop :=
  ∀ t : ℝ, ∀ z : Plane, ‖z‖ < R → HasSum
    (fun i : ℤ => character (-i) t *
      (Complex.I/4 * signedFactor H (k*R) i * cylindrical k i z))
    (pointKernel H k R t z)

theorem gap_lower {R q : ℝ} (hR : 0 < R) (t : ℝ) {z : Plane} (hz : ‖z‖ ≤ q*R) :
    (1-q)*R ≤ gap R t z := by
  have hn := norm_sub_norm_le (R • axis t) z
  rw [norm_smul,Real.norm_of_nonneg hR.le,axis_unit,mul_one] at hn
  exact (show (1-q)*R ≤ R-‖z‖ by linarith).trans hn

variable {ν : Measure Plane} [IsFiniteMeasure ν]

theorem kernel_mem {H : Profile} (d : Relations H) (h : Nicholson H)
    {q k R : ℝ} (h₁ : q < 1) (hk : 0 < k) (hR : 0 < R)
    (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R) (t : ℝ) : MemLp (pointKernel H k R t) 2 ν := by
  have hm : Measurable (fun z => H 0 |k * gap R t z|) :=
    (zero_measurable d).comp (by unfold gap; fun_prop : Measurable (fun z => k * gap R t z))
  have he : pointKernel H k R t =
      (fun z => Complex.I/4 * H 0 |k * gap R t z|) := by
    funext z
    rw [abs_of_nonneg (mul_nonneg hk.le (show 0 ≤ gap R t z from norm_nonneg _))]
    <;> rfl
  have hm' : Measurable (pointKernel H k R t) := by
    rw [he]
    exact measurable_const.mul hm
  refine MemLp.of_bound hm'.aestronglyMeasurable
    (‖Complex.I / 4‖ * (2 / Real.sqrt (k * ((1-q)*R)))) ?_
  filter_upwards [hz] with z hs
  have he₁ := mul_le_mul_of_nonneg_left (gap_lower hR t hs) hk.le
  have hp := mul_pos hk (mul_pos (sub_pos.mpr h₁) hR)
  rw [pointKernel,norm_mul]
  exact mul_le_mul_of_nonneg_left ((zero_decay h (hp.trans_le he₁)).trans
    (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hp)
      (Real.sqrt_le_sqrt he₁))) (norm_nonneg _)

def source {H : Profile} (d : Relations H) (h : Nicholson H)
    {q k R : ℝ} (h₁ : q < 1) (hk : 0 < k) (hR : 0 < R)
    (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R) (t : ℝ) : Field ν :=
  (kernel_mem d h h₁ hk hR hz t).toLp _

theorem source_value {H : Profile} (d : Relations H) (h : Nicholson H)
    {q k R : ℝ} (h₁ : q < 1) (hk : 0 < k) (hR : 0 < R)
    (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R) (t : ℝ) :
    ∀ᵐ z ∂ν, source d h h₁ hk hR hz t z = pointKernel H k R t z :=
  (kernel_mem d h h₁ hk hR hz t).coeFn_toLp

theorem graf_series {H : Profile} (d : Relations H) (h : Nicholson H)
    {q k R : ℝ} (h₁ : q < 1) (hk : 0 < k) (hR : 0 < R)
    (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R) (hg : InteriorGraf H k R) (t : ℝ) :
    ∀ᵐ z ∂ν, HasSum (fun i : ℤ => character (-i) t *
      (Complex.I/4 * signedFactor H (k*R) i * columns ν hk.le i z))
      (source d h h₁ hk hR hz t z) := by
  have hc : ∀ᵐ z ∂ν, ∀ i : ℤ, columns ν hk.le i z = cylindrical k i z :=
    ae_all_iff.mpr (columns_value ν hk.le)
  filter_upwards [hz,hc,source_value d h h₁ hk hR hz t] with z hs he hv
  simp_rw [he,hv]
  exact hg t z (hs.trans_lt (by nlinarith))

theorem expanded_source {H : Profile} (d : Relations H) (h : Nicholson H)
    {q k R : ℝ} (hq : 0 ≤ q) (h₁ : q < 1) (hk : 0 < k) (hR : 0 < R)
    (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R) (hg : InteriorGraf H k R) :
    Expansion (source d h h₁ hk hR hz)
      (pointMode (signedFactor H (k*R)) (columns ν hk.le)) :=
  graf_expansion (source_summable hq h₁ (k*R)).1 (source_nonneg q (k*R))
    (source_ae ν h hq h₁ hk hR hz) (graf_series d h h₁ hk hR hz hg)

def errorTerm (q k R : ℝ) (B : Response (Field ν)) :=
  2*k * responseBound B * (ν.real univ)^2 * columnSize q (k*R) *
    geometric q ^ index q (k*R) *
    majorSum (columnSize q (k*R)) (geometric q) (index q (k*R)) ^ 3

theorem data_upper {H : Profile} (d : Relations H) (h : Nicholson H)
    {q k R : ℝ} (hq : 0 ≤ q) (h₁ : q < 1) (hk : 0 < k) (hR : 0 < R)
    (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R) (hg : InteriorGraf H k R)
    (B : Response (Field ν)) :
    k * areaEnergy (measurement B (source d h h₁ hk hR hz) (source d h h₁ hk hR hz) 1) ≤
      lowBound (lowConstant q R) *
        areaEnergy (measurement B (outgoing ν k) (incoming ν k) (farPrefactor k)) +
      errorTerm q k R B := by
  obtain ⟨h₂,h₃⟩ := source_summable hq h₁ (k*R)
  obtain ⟨ho,hi⟩ := expansion_both ν hk.le hz
  have h₄ := graf_energy B h₂ (source_nonneg q (k*R)) (source_ae ν h hq h₁ hk hR hz)
    (graf_series d h h₁ hk hR hz hg) ho hi hk (signed_low h hq h₁ hk hR)
    (column_nonneg q (k*R)) (geometric_pos q).le (geometric_lt hq h₁).le
    (source_tail q (k*R))
  refine h₄.trans (add_le_add le_rfl ?_)
  have hs : 0 ≤ ∑' i : ℤ, sourceEnvelope q (k*R) i := tsum_nonneg (source_nonneg q (k*R))
  have hb : 0 ≤ responseBound B := sq_nonneg _
  have hp := column_nonneg q (k*R)
  have hρ := geometric_pos q
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs h₃ 3) (by positivity)

theorem data_lower {H : Profile} (d : Relations H) (h : Nicholson H)
    {q k R c : ℝ} (hq : 0 ≤ q) (h₁ : q < 1) (hk : 0 < k) (hR : 0 < R)
    (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R) (hg : InteriorGraf H k R)
    (hc : 0 < c) (hl : ∀ i, c ≤ k*R * ‖H i (k*R)‖^2)
    (B : Response (Field ν)) :
    areaEnergy (measurement B (outgoing ν k) (incoming ν k) (farPrefactor k)) ≤
      reverseCost c * k * R^2 *
        areaEnergy (measurement B (source d h h₁ hk hR hz) (source d h h₁ hk hR hz) 1) := by
  obtain ⟨ho,hi⟩ := expansion_both ν hk.le hz
  refine reverse_energy B (expanded_source d h hq h₁ hk hR hz hg) ho hi hk hc ?_
  intro i
  rw [signed_norm]
  exact hl i.natAbs

/-- A common difference response is enough. The common free point
singularity may be present in both P fields, including on the diagonal. -/
def SameProbe {H : Profile} (d : Relations H) (h : Nicholson H)
    {q k R : ℝ} (h₁ : q < 1) (hk : 0 < k) (hR : 0 < R)
    (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R) (B : Response (Field ν))
    (F P : Bool → ℝ → ℝ → ℂ) : Prop :=
  (∀ β α, F false β α - F true β α =
    measurement B (outgoing ν k) (incoming ν k) (farPrefactor k) β α) ∧
  ∀ β α, P false β α - P true β α =
    measurement B (source d h h₁ hk hR hz) (source d h h₁ hk hR hz) 1 β α

theorem same_of_pair {H : Profile} (d : Relations H) (h : Nicholson H)
    {q k R : ℝ} (h₁ : q < 1) (hk : 0 < k) (hR : 0 < R)
    (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R)
    (Q : Bool → Response (Field ν)) (F P : Bool → ℝ → ℝ → ℂ)
    (common : ℝ → ℝ → ℂ)
    (hf : ∀ i, F i = measurement (Q i) (outgoing ν k) (incoming ν k) (farPrefactor k))
    (hp : ∀ i β α, P i β α = common β α +
      measurement (Q i) (source d h h₁ hk hR hz) (source d h h₁ hk hR hz) 1 β α) :
    SameProbe d h h₁ hk hR hz (Q false-Q true) F P := by
  constructor
  · intro β α
    simp only [hf,measurement,ContinuousLinearMap.sub_apply,mul_sub]
  · intro β α
    simp only [hp,measurement,ContinuousLinearMap.sub_apply,mul_sub]
    ring

theorem two_sided {H : Profile} (d : Relations H) (h : Nicholson H)
    {q R k₀ : ℝ} (hq : 0 ≤ q) (h₁ : q < 1) (hR : 0 < R) (hk₀ : 0 < k₀) :
    ∃ A : ℝ, 0 < A ∧ ∀ (k : ℝ) (h₀ : k₀ ≤ k), InteriorGraf H k R →
      ∀ (ν : Measure Plane) [IsFiniteMeasure ν] (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R)
        (B : Response (Field ν)) (F P : Bool → ℝ → ℝ → ℂ),
      SameProbe d h h₁ (hk₀.trans_le h₀) hR hz B F P →
      arcError F^2 ≤ A * (k * boundaryErrorSq R P) ∧
      k * boundaryErrorSq R P ≤ R^2 * lowBound (lowConstant q R) * arcError F^2 +
        R^2 * errorTerm q k R B := by
  obtain ⟨c,hc,hl⟩ := lower_all h (mul_pos hk₀ hR)
  refine ⟨reverseCost c,reverse_positive hc,?_⟩
  intro k h₀ hg ν _ hz B F P hF
  have hk := hk₀.trans_le h₀
  have hu := data_upper d h hq h₁ hk hR hz hg B
  have hd := data_lower d h hq h₁ hk hR hz hg hc
    (fun n => hl n _ (mul_le_mul_of_nonneg_right h₀ hR.le)) B
  have he₁ : arcError F ^ 2 =
      areaEnergy (measurement B (outgoing ν k) (incoming ν k) (farPrefactor k)) := by
    rw [arc_sq,funext (fun t => funext (hF.1 t))]
  have he₂ : arcError P ^ 2 =
      areaEnergy (measurement B (source d h h₁ hk hR hz) (source d h h₁ hk hR hz) 1) := by
    rw [arc_sq,funext (fun t => funext (hF.2 t))]
  rw [boundary_scale hR.le,he₁,he₂]
  constructor
  · exact hd.trans_eq (by ring)
  · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hu (sq_nonneg R)).trans_eq ?_) <;> ring

#print axioms gap_lower
#print axioms kernel_mem
#print axioms source_value
#print axioms graf_series
#print axioms expanded_source
#print axioms data_upper
#print axioms data_lower
#print axioms same_of_pair
#print axioms two_sided

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
