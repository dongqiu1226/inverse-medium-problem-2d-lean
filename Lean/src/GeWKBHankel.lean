import GeWKBCommutator

/-!
Lemma 5.2, lines 1504–1507 and 1526. Candidate B inputs.
DLMF Eq. 10.17.5 at orders zero and one on the positive real axis,
and the fixed-order derivative identity H₀′ = −H₁.
No differentiated asymptotic or k-uniform patch estimate is assumed.
Bibliographic details remain to be checked in GeFourHours.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

abbrev Cylinder := ℕ → ℝ → ℂ

def hankelRoot (t : ℝ) := Real.sqrt (2/(π*t))
def hankelFirst (ν : ℕ) (t : ℝ) :=
  (hankelRoot t:ℂ)*PhaseLift.wave (t - (ν:ℝ)*π/2 - π/4) *
    (1 + Complex.I * (((4*(ν:ℝ)^2 - 1)/(8*t):ℝ):ℂ))

def TwoOrders (H : Cylinder) :=
  (∀ t : ℝ, 0 < t → HasDerivAt (H 0) (-(H 1 t)) t) ∧
    ∃ C T : ℝ, 0 ≤ C ∧ 0 < T ∧
      ∀ ν : ℕ, ν ≤ 1 → ∀ t : ℝ, T ≤ t →
        ‖H ν t - hankelFirst ν t‖ ≤ C*hankelRoot t/t^2

def hankelScale (k : ℝ) := (Real.sqrt k:ℂ)*Complex.I/4
def freeRay (H : Cylinder) (k r : ℝ) := hankelScale k*H 0 (k*r)
def freesource (H : Cylinder) (y : Plane) (k : ℝ) (x : Plane) :=
  freeRay H k ‖x-y‖

def flatPrincipal (r : ℝ) := factor*rayWeight r
def flatSecondary (r : ℝ) := -factor*rayCorrection r
def flatRay (k r : ℝ) := PhaseLift.Single.wkb k r (flatPrincipal r) (flatSecondary r)

theorem flat_ratio {r : ℝ} (hr : 0 < r) :
    flatSecondary r = flatPrincipal r/(8*r) := by
  unfold flatSecondary flatPrincipal rayCorrection
  field_simp
  <;> ring

theorem flat_principal_eq {r : ℝ} (hr : 0 < r) :
    flatPrincipal r = (Real.sqrt (8*π*r))⁻¹ := by
  exact principal_eq (j := flat) (s := r) (θ := 0) hr

theorem hankel_scale_norm (k : ℝ) :
    ‖hankelScale k‖ = Real.sqrt k/4 := by
  rw [hankelScale,norm_div,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  norm_num

theorem scale_root {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    Real.sqrt k/4*hankelRoot (k*r) = flatPrincipal r := by
  rw [flat_principal_eq hr,hankelRoot]
  have hh := Real.pi_pos
  have ht : (Real.sqrt k/4*Real.sqrt (2/(π*(k*r))))^2 =
      ((Real.sqrt (8*π*r))⁻¹)^2 := by
    rw [mul_pow,div_pow,Real.sq_sqrt hk.le,Real.sq_sqrt (by positivity),
      inv_pow,Real.sq_sqrt (by positivity)]
    field_simp
    <;> ring
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp ht

theorem wave_additive (t u : ℝ) :
    PhaseLift.wave (t+u) = PhaseLift.wave t * PhaseLift.wave u := by
  simp only [PhaseLift.wave,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem wave_quarter : PhaseLift.wave (π/2) = Complex.I := by
  unfold PhaseLift.wave
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    Real.cos_pi_div_two,Real.sin_pi_div_two]
  simp

#print axioms flat_ratio
#print axioms flat_principal_eq
#print axioms hankel_scale_norm
#print axioms scale_root
#print axioms wave_additive
#print axioms wave_quarter
end Helmholtz.Paper.WKB
end
