import InxSignedTail
import DiskGraf

/-!
Paper 1447–1473, Lemma 5.1. The source circle has radius R and the spatial
measure may be any finite measure supported on the closed qR disk, 0 ≤ q < 1.
All integer orders are retained. The estimates below are independent of the
choice of measure, including one weighted by the difference of the media.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration

def majorant (D ρ : ℝ) (N : ℕ) (i : ℤ) :=
  D * (if i.natAbs ≤ N then 1 else ρ^i.natAbs)

def majorSum (D ρ : ℝ) (N : ℕ) :=
  D * ((2*(N:ℝ)+1) + (1-Real.sqrt ρ)⁻¹)

theorem major_nonneg {D ρ : ℝ} (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (N : ℕ) (i : ℤ) :
    0 ≤ majorant D ρ N i := by
  unfold majorant
  split <;> positivity

theorem major_summable {D ρ : ℝ} (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (hr : ρ < 1) (N : ℕ) :
    Summable (majorant D ρ N) ∧ (∑' i, majorant D ρ N i) ≤ majorSum D ρ N := by
  let W := 2*N+1
  have hn := Real.sqrt_nonneg ρ
  have hl : Real.sqrt ρ < 1 := by nlinarith [Real.sq_sqrt hρ]
  let g (j : ℕ) := blockStep W j + (Real.sqrt ρ)^j
  have hg : HasSum g ((W:ℝ)+(1-Real.sqrt ρ)⁻¹) :=
    (blockStep_sum W).add (hasSum_geometric_of_lt_one hn hl)
  have hh : HasSum (fun i : ℤ => D * g (zigzag i)) (majorSum D ρ N) := by
    rw [majorSum,show 2*(N:ℝ)+1 = W by unfold W; push_cast <;> ring]
    exact (zigzag.hasSum_iff.mpr hg).mul_left _
  have he (i : ℤ) : majorant D ρ N i ≤ D * g (zigzag i) := by
    unfold majorant g
    refine mul_le_mul_of_nonneg_left ?_ hD
    have hz := zigzag_bounds i
    split
    next hi =>
      have hW : zigzag i < W := by unfold W; omega
      rw [blockStep,if_pos hW]
      exact le_add_of_nonneg_right (by positivity)
    next hi =>
      have hb : 0 ≤ blockStep W (zigzag i) := by unfold blockStep; split <;> norm_num
      refine le_trans ?_ (le_add_of_nonneg_left hb)
      calc
        _ = (Real.sqrt ρ)^(2*i.natAbs) := by rw [pow_mul,Real.sq_sqrt hρ]
        _ ≤ _ := pow_le_pow_of_le_one hn hl.le hz.1
  have hs := Summable.of_nonneg_of_le (major_nonneg hD hρ N) he hh.summable
  exact ⟨hs,(hs.tsum_le_tsum he hh.summable).trans_eq hh.tsum_eq⟩

theorem geometric_sum_int {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1) :
    Summable (fun i : ℤ => ρ^i.natAbs) ∧
      (∑' i : ℤ, ρ^i.natAbs) ≤ majorSum 1 ρ 0 := by
  have h : majorant 1 ρ 0 = fun i : ℤ => ρ^i.natAbs := by
    funext i
    unfold majorant
    rw [one_mul]
    split
    next hi => rw [show i.natAbs = 0 by omega,pow_zero]
    next hi => rfl
  rw [← h]
  exact major_summable zero_le_one hρ hr 0

theorem bessel_measurable (n : ℕ) : Measurable (bessel n) := by
  change Measurable (fun t : ℝ => ∑' j, besselTerm n j t)
  have h (j : ℕ) : Measurable (fun t : ℝ => besselTerm n j t) := by
    unfold besselTerm
    fun_prop
  exact Measurable.tsum h

theorem wide_coord_continuous : Continuous Angular.coord := by
  have he : Angular.coord = fun z : Plane => (z 0 : ℂ) + (z 1 : ℂ) * Complex.I := by
    funext z
    apply Complex.ext <;> simp [Angular.coord]
  rw [he]
  fun_prop

theorem cylindrical_measurable (k : ℝ) (i : ℤ) : Measurable (cylindrical k i) := by
  have hU : Measurable Angular.unitCoord := by
    unfold Angular.unitCoord
    exact wide_coord_continuous.measurable.div (by fun_prop)
  have h (n : ℕ) : Measurable (fun x : Plane => bessel n (k*‖x‖)) :=
    (bessel_measurable n).comp (by fun_prop : Measurable (fun x : Plane => k*‖x‖))
  cases i with
  | ofNat j => exact (hU.pow_const j).mul (h j)
  | negSucc j =>
    change Measurable (fun x : Plane => (-1:ℂ)^(j+1) * (conj (Angular.unitCoord x))^(j+1) *
      bessel (j+1) (k*‖x‖))
    have hj := h (j+1)
    fun_prop

theorem cylindrical_abs (k : ℝ) (i : ℤ) (x : Plane) :
    ‖cylindrical k i x‖ ≤ ‖bessel i.natAbs (k*‖x‖)‖ := by
  have hu : ‖Angular.unitCoord x‖ ≤ 1 := by
    by_cases h : x = 0
    · simp [h,Angular.unitCoord,Angular.coord]
    rw [Angular.unitCoord,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      Angular.coord_norm,div_self (norm_ne_zero_iff.mpr h)]
  have hw (j : ℕ) : ‖Angular.unitCoord x‖^j * ‖bessel j (k*‖x‖)‖ ≤ ‖bessel j (k*‖x‖)‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)
  cases i with
  | ofNat j =>
    simp only [cylindrical,norm_mul,norm_pow]
    exact hw j
  | negSucc j =>
    simp only [cylindrical,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_conj]
    exact hw (j+1)

theorem cylindrical_unit {k : ℝ} (hk : 0 ≤ k) (i : ℤ) (z : Plane) :
    ‖cylindrical k i z‖ ≤ 1 :=
  (cylindrical_abs k i z).trans (bessel_unit (mul_nonneg hk (norm_nonneg _)) _)

variable (ν : Measure Plane) [IsFiniteMeasure ν]

theorem column_mem {k : ℝ} (hk : 0 ≤ k) (i : ℤ) :
    MemLp (cylindrical k i) 2 ν :=
  MemLp.of_bound (cylindrical_measurable k i).aestronglyMeasurable 1
    (Eventually.of_forall (cylindrical_unit hk i))

def columns {k : ℝ} (hk : 0 ≤ k) (i : ℤ) : Lp ℂ 2 ν :=
  (column_mem ν hk i).toLp _

theorem columns_value {k : ℝ} (hk : 0 ≤ k) (i : ℤ) :
    ∀ᵐ z ∂ν, columns ν hk i z = cylindrical k i z := (column_mem ν hk i).coeFn_toLp

def sourceEnvelope (q x : ℝ) : ℤ → ℝ :=
  majorant (columnSize q x) (geometric q) (index q x)

theorem source_summable {q : ℝ} (hq : 0 ≤ q) (h₁ : q < 1) (x : ℝ) :
    Summable (sourceEnvelope q x) ∧
    (∑' i, sourceEnvelope q x i) ≤ majorSum (columnSize q x) (geometric q) (index q x) :=
  major_summable (column_nonneg q x) (geometric_pos q).le (geometric_lt hq h₁) _

theorem source_nonneg (q x : ℝ) (i : ℤ) : 0 ≤ sourceEnvelope q x i :=
  major_nonneg (column_nonneg q x) (geometric_pos q).le _ _

theorem source_tail (q x : ℝ) (i : ℤ) (hi : index q x < i.natAbs) :
    sourceEnvelope q x i ≤ columnSize q x * geometric q ^ i.natAbs := by
  rw [sourceEnvelope,majorant,if_neg (not_le_of_gt hi)]

theorem source_pointwise {H : Profile} (h : Nicholson H) {q k R : ℝ}
    (hq : 0 ≤ q) (h₁ : q < 1) (hk : 0 < k) (hR : 0 < R)
    {z : Plane} (hz : ‖z‖ ≤ q*R) (i : ℤ) :
    ‖signedFactor H (k*R) i‖/4 * ‖cylindrical k i z‖ ≤ sourceEnvelope q (k*R) i := by
  have hx := mul_pos hk hR
  have hp : 0 ≤ splitRatio q * (k*R) := (mul_pos (split_pos hq) hx).le
  unfold sourceEnvelope majorant
  split
  next hi =>
    have hn := (Nat.le_floor_iff hp).mp hi
    rw [mul_one,columnSize,signed_norm]
    refine (mul_le_of_le_one_right (by positivity) (cylindrical_unit hk.le i z)).trans ?_
    exact div_le_div_of_nonneg_right (low_norm h hq h₁ hx hn) (by norm_num)
  next hi =>
    refine (mul_le_mul_of_nonneg_left (cylindrical_abs k i z) (by positivity)).trans ?_
    have hyx : k * ‖z‖ ≤ q*(k*R) :=
      (mul_le_mul_of_nonneg_left hz hk.le).trans_eq (by ring)
    exact signed_high h hq h₁ hx (by positivity) hyx i (lt_of_not_ge hi)

theorem source_ae {H : Profile} (h : Nicholson H) {q k R : ℝ}
    (hq : 0 ≤ q) (h₁ : q < 1) (hk : 0 < k) (hR : 0 < R)
    (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R) (i : ℤ) :
    ∀ᵐ z ∂ν, ‖signedFactor H (k*R) i‖/4 * ‖columns ν hk.le i z‖ ≤
      sourceEnvelope q (k*R) i := by
  filter_upwards [hz,columns_value ν hk.le i] with z hs he
  rw [he]
  exact source_pointwise h hq h₁ hk hR hs i

#print axioms major_nonneg
#print axioms major_summable
#print axioms geometric_sum_int
#print axioms bessel_measurable
#print axioms cylindrical_measurable
#print axioms cylindrical_abs
#print axioms cylindrical_unit
#print axioms column_mem
#print axioms columns_value
#print axioms source_summable
#print axioms source_nonneg
#print axioms source_tail
#print axioms source_pointwise
#print axioms source_ae

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
