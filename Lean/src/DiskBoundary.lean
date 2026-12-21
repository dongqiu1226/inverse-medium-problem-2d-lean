import DiskPoint

/-!
# Boundary arc-length norm in the disk example

Class C, Lemmas 5.1 and 5.8. Each angular parameter on a circle of
radius R carries R dθ. This is a measure on the parameter interval.
The square of the norm for two endpoint variables thus has a factor
R². No boundary restriction of an L² representative is taken.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Real
namespace Helmholtz.Optimality.AngularParity.Disk
open Helmholtz.Radial Helmholtz.Simple.CircularData

def radiusArc (R : ℝ) : Measure ℝ := ENNReal.ofReal R • arc

theorem finite_radius (R : ℝ) : IsFiniteMeasure (radiusArc R) := by
  constructor
  rw [radiusArc,Measure.smul_apply,smul_eq_mul,arc_mass]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem boundary_pair {R : ℝ} (hR : 0 ≤ R) :
    (radiusArc R).prod (radiusArc R) = ENNReal.ofReal (R^2) • (arc.prod arc) := by
  letI := finite_radius R
  ext s hs
  rw [Measure.prod_apply hs,Measure.smul_apply,Measure.prod_apply hs]
  unfold radiusArc
  rw [lintegral_smul_measure]
  simp only [Measure.smul_apply,smul_eq_mul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← mul_assoc,← ENNReal.ofReal_mul hR,pow_two]

def boundaryErrorSq (R : ℝ) (P : Bool → ℝ → ℝ → ℂ) :=
  ∫ z, ‖P false z.1 z.2 - P true z.1 z.2‖^2 ∂((radiusArc R).prod (radiusArc R))

theorem boundary_scale {R : ℝ} (hR : 0 ≤ R) (P : Bool → ℝ → ℝ → ℂ) :
    boundaryErrorSq R P = R^2 * arcError P^2 := by
  rw [boundaryErrorSq,boundary_pair hR,integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _),
    smul_eq_mul,arc_sq]
  <;> rfl

def tailFactor (x : ℝ) :=
  (4/5:ℝ)^cutoffIndex x * (2*(cutoffIndex x : ℝ)+11)^3

theorem surface_comparison {k R a : ℝ} (hR : 1 ≤ R) {P F : Bool → ℝ → ℝ → ℂ}
    (he : k * arcError P^2 ≤ 8*π * arcError F^2 + nearTail k R a) :
    k * boundaryErrorSq R P ≤ 8*π*R^2 * arcError F^2 +
      32 * (2*π)^2 * k^3 * a^2 * (area μ)^2 * tailFactor (k*R) := by
  have hr := zero_lt_one.trans_le hR
  rw [boundary_scale hr.le,← mul_assoc,mul_comm k,mul_assoc]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg R)).trans_eq ?_
  unfold nearTail tailFactor periodC periodR
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  change R^2 * (8*π*arcError F^2 + 32*(2*π)^2*k^3*a^2*(area μ)^2*
      (4/5:ℝ)^cutoffIndex (k*R)*(2*(cutoffIndex (k*R):ℝ)+11)^3/R^2) = _
  field_simp <;> ring

def windowFactor (k R : ℝ) (N : ℕ) :=
  (64*π)^2 * R^2 * ((Real.exp 1/4)^truncation N)^2 + 32*(2*π)^2 * tailFactor (k*R)

theorem squared_amplitude {k R a : ℝ} (hk : 0 < k) (N : ℕ) :
    8*π*R^2 * (64*π*(k*Real.sqrt k / Real.sqrt (8*π))*a*area μ*
      (Real.exp 1/4)^truncation N)^2 +
      32*(2*π)^2*k^3*a^2*(area μ)^2*tailFactor (k*R) =
    k * (k^2*a^2*(area μ)^2*windowFactor k R N) := by
  unfold windowFactor
  have hp := Real.pi_pos
  simp only [mul_pow,div_pow,Real.sq_sqrt hk.le,Real.sq_sqrt (by positivity : 0 ≤ 8*π)]
  field_simp <;> ring

/-- No positive lower endpoint k₀ enters this inequality. -/
theorem boundary_measurement {H : Profile} (d : Relations H) (h : Nicholson H)
    (hLimit : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead))
    {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 1 ≤ N) (hlarge : (2*freeC*B)^2 ≤ N)
    {m b k : ℝ} (hm : 2 ≤ m) (hb : |b| ≤ B) (hk : 0 < k) (hK : k ≤ 2*N/Real.exp 1)
    {R : ℝ} (hR : 1 ≤ R) (hg : ScalarGraf H k R)
    {F P : Bool → ℝ → ℝ → ℂ} (hF : measured H k N (b/(N:ℝ)^m) F)
    (hP : pointMeasured H k R N (b/(N:ℝ)^m) P) :
    boundaryErrorSq R P ≤ k^2*(|b|/(N:ℝ)^m)^2*(area μ)^2*windowFactor k R N := by
  have he := joint_data_energy d h hLimit hB hN hlarge hm hb hk hK hR hg hF hP
  have hf := (measurement_bound d h hLimit hB hN hlarge hm hb hk hK hF).2
  have hf₀ : 0 ≤ arcError F := Real.sqrt_nonneg _
  apply le_of_mul_le_mul_left _ hk
  refine (surface_comparison hR he).trans ?_
  rw [← squared_amplitude hk N]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf₀ hf 2) (by positivity)) le_rfl

theorem at_zero_factor {k R : ℝ} (h₀ : 0 ≤ k*R) (hx : k*R ≤ 1) (N : ℕ) :
    windowFactor k R N ≤ (64*π)^2 * R^2 + 32*(2*π)^2 * 11^3 := by
  have hm : cutoffIndex (k*R) = 0 := by
    have he : (cutoffIndex (k*R) : ℝ) ≤ 3*(k*R)/4 :=
      Nat.floor_le (by positivity)
    have hl : (cutoffIndex (k*R) : ℝ) < 1 := by linarith
    have hl' : cutoffIndex (k*R) < 1 := by exact_mod_cast hl
    omega
  have ht : (Real.exp 1/4)^truncation N ≤ 1 := pow_le_one₀ finite_ratio.1.le finite_ratio.2.le
  unfold windowFactor tailFactor
  simp only [hm,pow_zero,Nat.cast_zero,mul_zero,zero_add,one_mul]
  exact add_le_add (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) ht)) le_rfl

theorem small_frequency_boundary {H : Profile} (d : Relations H) (h : Nicholson H)
    (hLimit : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead))
    {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 1 ≤ N) (hlarge : (2*freeC*B)^2 ≤ N)
    {m b k : ℝ} (hm : 2 ≤ m) (hb : |b| ≤ B) (hk : 0 < k) (hK : k ≤ 2*N/Real.exp 1)
    {R : ℝ} (hR : 1 ≤ R) (hx : k*R ≤ 1) (hg : ScalarGraf H k R)
    {P : Bool → ℝ → ℝ → ℂ} (hP : pointMeasured H k R N (b/(N:ℝ)^m) P) :
    boundaryErrorSq R P ≤ k^2*(|b|/(N:ℝ)^m)^2*(area μ)^2 *
      ((64*π)^2 * R^2 + 32*(2*π)^2 * 11^3) := by
  obtain ⟨F,hF,_⟩ := unique_measurement d h hLimit hB hN hlarge hm hb hk hK
  refine (boundary_measurement d h hLimit hB hN hlarge hm hb hk hK hR hg hF hP).trans ?_
  exact mul_le_mul_of_nonneg_left
    (at_zero_factor (mul_nonneg hk.le (zero_le_one.trans hR)) hx N) (by positivity)

#print axioms finite_radius
#print axioms boundary_pair
#print axioms boundary_scale
#print axioms surface_comparison
#print axioms squared_amplitude
#print axioms boundary_measurement
#print axioms at_zero_factor
#print axioms small_frequency_boundary

end Helmholtz.Optimality.AngularParity.Disk
end
