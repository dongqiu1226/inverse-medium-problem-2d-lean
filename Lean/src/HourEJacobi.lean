import HourECurvature
import GeArcWronskian

/-! Estimate the actual coefficient (8π j(d))^(-1/2) against its
Euclidean value. Normalize the Jacobi field by Euclidean length and
time by optical length before using the Volterra estimate. -/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Set MeasureTheory Filter Helmholtz.Data Metric
open Helmholtz.Simple.OpticalVariation
open Helmholtz.Concentration.P1S5Geometry (closeTwo flatHalf arcDistance)
open Helmholtz.Concentration.Lines.Endpoint (segmentEquation jacobi_amplitude
  circlePoint circlePoint_norm)
open Helmholtz.Simple.FiniteMorse.RealArc (JacobiOn)
open Helmholtz.WFB1.Rays (gauss)
open Helmholtz.P1ChordArea (Pair)
open scoped Real ContDiff
set_option maxHeartbeats 2700000

def jacobiCostE (B : ℝ) := 320*B^2
def inverseRootE (r : ℝ) := 1 / Real.sqrt (8*π*r)
def chordLengthE (B : ℝ) (z : Pair) :=
  ‖circlePoint B z.2-circlePoint B z.1‖

/-- The curve need not be selected measurably. The curvature bound
used below is uniform on the entire plane. -/
def rayAmplitudeE (n : Medium) (d a : ℝ) : Prop :=
  ∃ γ : ℝ → Plane, ∃ j p : ℝ → ℝ,
    JacobiOn (gauss n ∘ γ) j p d ∧ j 0 = 0 ∧ p 0 = 1 ∧
      a = (Real.sqrt (8*π*j d))⁻¹

variable {B M L d a ρ : ℝ} {n : Medium} {z : Pair}

theorem jacobiCostE_large (hb : 1 ≤ B) : 1 ≤ jacobiCostE B := by
  unfold jacobiCostE
  nlinarith

theorem smallE_bounds (hb : 1 ≤ B) (hm : 0 ≤ M)
    (ht : jacobiCostE B*M ≤ 1/8) :
    M ≤ jacobiCostE B*M ∧ M ≤ 1/2 ∧ 8*M*B^2 ≤ 1 := by
  have h := le_mul_of_one_le_left hm (jacobiCostE_large hb)
  refine ⟨h, by linarith,?_⟩
  unfold jacobiCostE at ht
  linarith

theorem normalizeE_jacobi (hn : closeTwo n.n M)
    (hb : 1 ≤ B) (ht : jacobiCostE B*M ≤ 1/8)
    (hL : 0 < L) (hd : |d-L| ≤ M*L) (hu : L ≤ 2*B)
    {γ : ℝ → Plane} {j p : ℝ → ℝ}
    (hj : JacobiOn (gauss n ∘ γ) j p d) (h₀ : j 0 = 0) (h₁ : p 0 = 1) :
    segmentEquation (fun t => j (d*t)/L) (fun t => p (d*t)*d/L)
      (fun t => d^2*gauss n (γ (d*t))) (jacobiCostE B*M) := by
  have hM := hn.sign
  obtain ⟨he,hm,_⟩ := smallE_bounds hb hM ht
  have hml := mul_le_mul_of_nonneg_right hm hL.le
  obtain ⟨hdl,hdu⟩ := abs_le.mp hd
  have hpos : 0 < d := by linarith
  have hmax : d ≤ 4*B := by linarith
  refine ⟨by simp [h₀],?_,?_⟩
  · dsimp
    rw [mul_zero,h₁,one_mul,div_sub_one hL.ne',abs_div,abs_of_pos hL]
    exact ((div_le_iff₀ hL).mpr hd).trans he
  intro t ht'
  have hdt : d*t ∈ Icc (0:ℝ) d :=
    ⟨mul_nonneg hpos.le ht'.1,mul_le_of_le_one_right hpos.le ht'.2⟩
  have hφ : HasDerivAt (fun r : ℝ => d*r) d t := by
    simpa using (hasDerivAt_id' t).const_mul d
  obtain ⟨hj',hp'⟩ := hj _ hdt
  refine ⟨(hj'.comp t hφ).div_const L,?_,?_⟩
  · convert! ((hp'.comp t hφ).mul_const d).div_const L using 1
    simp only [Function.comp_apply]
    ring
  · rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul (pow_le_pow_left₀ hpos.le hmax 2)
      (gaussE_bound hn hm _) (abs_nonneg _) (sq_nonneg _)).trans_eq ?_
    unfold jacobiCostE
    ring

theorem inverseRootE_compare {r : ℝ} (hr : 0 < r) (h : r ≤ L) :
    0 ≤ inverseRootE L ∧ inverseRootE L ≤ inverseRootE r := by
  have hL := hr.trans_le h
  unfold inverseRootE
  exact ⟨by positivity,one_div_le_one_div_of_le (by positivity)
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (by positivity)))⟩

theorem amplitudeE_relative (hn : closeTwo n.n M) (hb : 1 ≤ B)
    (ht : jacobiCostE B*M ≤ 1/8) (hρ : 0 < ρ) (hl : ρ ≤ chordLengthE B z)
    (ha : rayAmplitudeE n (arcDistance B n z) a) :
    |a - inverseRootE (chordLengthE B z)| ≤
      inverseRootE ρ * (6*(jacobiCostE B*M)) := by
  let d := arcDistance B n z
  let L := chordLengthE B z
  have hL : 0 < L := hρ.trans_le hl
  have hB := zero_lt_one.trans_le hb
  have hp := circlePoint_norm hB z.1
  have hq := circlePoint_norm hB z.2
  have hu : L ≤ 2*B := (norm_sub_le _ _).trans (by rw [hp,hq]; linarith)
  have hm := (smallE_bounds hb hn.sign ht).2.1
  have hd : |d-L| ≤ M*L := lengthE_relative hn hm (mem_closedBall_zero_iff.mpr hp.le)
    (mem_closedBall_zero_iff.mpr hq.le)
  obtain ⟨γ,j,p,hj,h₀,h₁,rfl⟩ := ha
  obtain ⟨hpos,herr⟩ := jacobi_amplitude
    (normalizeE_jacobi hn hb ht hL hd hu hj h₀ h₁) ht
  simp only [mul_one] at hpos herr
  have he : (Real.sqrt (8*π*j d))⁻¹ =
      inverseRootE L * (1/Real.sqrt (j d/L)) := by
    have hsplit : 8*π*j d = (8*π*L)*(j d/L) := by field_simp
    rw [hsplit,Real.sqrt_mul (by positivity : 0 ≤ 8*π*L),inverseRootE,
      one_div,one_div,mul_inv_rev,mul_comm]
  obtain ⟨h₁,h₂⟩ := inverseRootE_compare hρ hl
  change |(Real.sqrt (8*π*j d))⁻¹ - inverseRootE L| ≤ _
  rw [he,← mul_sub_one,abs_mul,abs_of_nonneg h₁]
  exact mul_le_mul h₂ herr (abs_nonneg _) (h₁.trans h₂)

end Helmholtz.P1S5Flow.Perturb
end
