import CoHankelProfile

/-! Paper 929–934. Exact phase factoring before taking norms, retaining
the normalization iσ/(4h²) of the two-dimensional free kernel. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal ComplexConjugate ContDiff
namespace Helmholtz.Paper.Window
open Helmholtz.Concentration Helmholtz.Paper.WKB
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

variable {R r B a b σ : ℝ}

variable {H F : ℝ → ℂ} {u : Plane × Plane → ℂ}

def radialH (H : ℝ → ℂ) (E h d : ℝ) := H (Real.sqrt E*d/h)

def carrier (h : ℝ) (η y : Plane) : ℂ :=
  Complex.exp (Complex.I * (inner ℝ y η:ℂ) / (h:ℂ))

def conePacket (u : Plane × Plane → ℂ) (h : ℝ) (η y : Plane) :=
  carrier h η y * u (y,η)

def prefactor (h σ : ℝ) :=
  (σ:ℂ) * Complex.I / ((4*h^2:ℝ):ℂ) * (Real.sqrt h:ℂ)

theorem carrier_join (σ h t e : ℝ) (hh : 0 < h) :
    Complex.exp (Complex.I*(σ:ℂ)*((t/h:ℝ):ℂ)) *
      Complex.exp (Complex.I*(e:ℂ)/(h:ℂ)) =
    Complex.exp (Complex.I*((1/h:ℝ):ℂ)*((e+σ*t:ℝ):ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem radial_factor (hf : HankelProfile σ H F) {t h : ℝ}
    (ht : 0 < t) (hh : 0 < h) :
    H (t/h) = (Real.sqrt h:ℂ) * Complex.exp (Complex.I*(σ:ℂ)*((t/h:ℝ):ℂ)) *
      (F (h/t) / (Real.sqrt t:ℂ)) := by
  rw [hf.2 _ (div_pos ht hh),inv_div,Real.sqrt_div ht.le,Complex.ofReal_div,Complex.ofReal_div,
    div_div_eq_mul_div]
  ring

theorem packet_formula (hs : R < r) (ha : 0 < a)
    (hf : HankelProfile σ H F) (hu : coneSymbol r B σ u)
    {p : RayParam} (hp : p ∈ rayParams R B a b) (hh : 0 < height p) (y : Plane) :
    freeHankel (height p) σ (radialH H (energyAt p) (height p)) (viewer p) y *
      conePacket u (height p) (momentum p) y =
    prefactor (height p) σ * (oscillation (1/height p) (radialPhase σ p) y *
      packet F u p y) := by
  by_cases hz : u (y,momentum p) = 0
  · simp [conePacket,packet,hz]
  have hy := (hu.2 (y,momentum p) (subset_closure hz)).2
  have hd := distance_pos hs ha (cone_graph hp hy)
  have he : radialPhase σ p y = inner ℝ y (momentum p) + σ * radialDistance p y := by
    unfold radialPhase freePhase radialDistance
    ring
  have ht : radialH H (energyAt p) (height p) (dist (viewer p) y) =
      H (radialDistance p y / height p) := by
    rw [dist_comm,dist_eq_norm]
    rfl
  unfold freeHankel conePacket carrier prefactor packet WKB.oscillation
  rw [ht,radial_factor hf hd hh,he,← carrier_join _ _ _ _ hh]
  ring

theorem direct_packet (hs : R < r) (ha : 0 < a)
    (hf : HankelProfile σ H F) (hu : coneSymbol r B σ u)
    {p : RayParam} (hp : p ∈ rayParams R B a b) (hh : 0 < height p) :
    freeAction (height p) σ (radialH H (energyAt p) (height p))
      (conePacket u (height p) (momentum p)) (viewer p) =
    prefactor (height p) σ * phaseIntegral (sourceCone r B σ (momentum p))
      (1/height p) (radialPhase σ p) (packet F u p) := by
  unfold freeAction phaseIntegral
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,← integral_const_mul]
  · exact integral_congr_ae (Eventually.of_forall (packet_formula hs ha hf hu hp hh))
  intro y hy
  have hz : packet F u p y = 0 := by
    by_contra h
    exact hy (packet_support F hu p (subset_closure h))
  rw [hz,mul_zero]

theorem prefactor_bound (hσ : |σ| = 1) {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) :
    ‖prefactor h σ‖ ≤ (h^2)⁻¹ := by
  have hs : Real.sqrt h ≤ 1 := by simpa using Real.sqrt_le_sqrt h₁
  rw [prefactor,norm_mul,norm_div,norm_mul,Complex.norm_I,mul_one]
  simp only [Complex.norm_real,Real.norm_eq_abs,hσ,abs_of_pos (show 0 < 4*h^2 by positivity),
    abs_of_nonneg (Real.sqrt_nonneg h)]
  field_simp
  <;> linarith

#print axioms carrier_join
#print axioms radial_factor
#print axioms packet_formula
#print axioms direct_packet
#print axioms prefactor_bound
end Helmholtz.Paper.Window
end
