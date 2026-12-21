import ScScaleSchur
import ScLeftUniform

/-!
Lemma 4.2, lines 822–829. The kernel of left quantization
has two spatial moments with no loss. The constants for
these three estimates depend on fixed symbol seminorms.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def phaseScale (h : ℝ) := 2*Real.pi*h
def leftPhase (h : ℝ) (a : Phase → ℝ) (x y : Plane) : ℂ :=
  (((phaseScale h)^2:ℝ):ℂ)⁻¹ *
    inverseIntegral (symbolRow (complexPhaseSymbol a) x) (diagonalScale (phaseScale h) x y)

def momentCap (a : Phase → ℝ) (D : ℝ) : Prop :=
  ∀ n : ℕ, n ≤ 5 → ∀ x z,
    ‖z‖^n * ‖inverseIntegral (symbolRow (complexPhaseSymbol a) x) z‖ ≤ D

def twoMoments (h D : ℝ) (F : SpatialKernel) : Prop :=
  ∀ x y, ∀ n : ℕ, n ≤ 2 →
    ‖x-y‖^n * ‖F x y‖ ≤ (phaseScale h)^n * D * diagonalTail (phaseScale h) x y

variable {h D C : ℝ} {a : Phase → ℝ}

theorem phase_scale_pos (hh : 0 < h) : 0 < phaseScale h := by
  unfold phaseScale
  positivity

theorem left_phase_eq (hh : 0 < h) (κ : SpatialKernel) (a : Phase → ℝ) (x y : Plane) :
    Helmholtz.Paper.SmoothRows.left h κ a x y = κ x y * leftPhase h a x y := by
  rw [left_formula hh,leftPhase,phaseScale,diagonalScale,div_eq_mul_inv,mul_assoc]

theorem moment_cap (ha : ContDiff ℝ ∞ a) (hs : HasCompactSupport a) :
    ∃ D : ℝ, 0 < D ∧ momentCap a D := by
  obtain ⟨hc,hk⟩ := complex_symbol_data ha hs
  choose C hC hb using fun n : ℕ ↦ uniform_moment n hc hk
  have h₀ : 0 ≤ ∑ n ∈ Finset.range 6, C n :=
    Finset.sum_nonneg fun n _ ↦ (hC n).le
  refine ⟨(∑ n ∈ Finset.range 6, C n)+1,by positivity,?_⟩
  intro n hn x z
  exact (hb n x z).trans ((Finset.single_le_sum (f := C) (fun j _ ↦ (hC j).le)
    (Finset.mem_range.mpr (show n < 6 by omega))).trans (le_add_of_nonneg_right zero_le_one))

theorem moment_enlarge (ha : momentCap a D) (hd : D ≤ C) : momentCap a C :=
  fun n hn x z ↦ (ha n hn x z).trans hd

theorem moment_tail (ha : momentCap a D) {n : ℕ} (hn : n ≤ 2) (x z : Plane) :
    ‖z‖^n * ‖inverseIntegral (symbolRow (complexPhaseSymbol a) x) z‖ ≤
      8*D*radialTail ‖z‖ := by
  unfold radialTail
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  rcases le_total ‖z‖ 1 with h | h
  · have h₀ := ha n (by omega) x z
    have h₁ : (1+‖z‖)^3 ≤ (2:ℝ)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans (by nlinarith only [h₀])
  have h₀ := ha (n+3) (by omega) x z
  rw [pow_add] at h₀
  have h₁ : (1+‖z‖)^3 ≤ (2*‖z‖)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [mul_pow] at h₁
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans (by nlinarith only [h₀])

theorem phase_moments (hh : 0 < h) (ha : momentCap a D) :
    twoMoments h (8*D) (leftPhase h a) := by
  intro x y n hn
  let s := phaseScale h
  have hs : 0 < s := phase_scale_pos hh
  let z := diagonalScale s x y
  have hz : ‖x-y‖ = s*‖z‖ := by
    unfold z diagonalScale
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_inv_cancel_left₀ hs.ne']
  unfold leftPhase diagonalTail
  rw [hz,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),mul_pow]
  have he := mul_le_mul_of_nonneg_left (moment_tail ha hn x z)
    (by positivity : 0 ≤ s^n*(s^2)⁻¹)
  change s^n * ‖z‖^n * ((s^2)⁻¹ * ‖inverseIntegral (symbolRow (complexPhaseSymbol a) x) z‖)
    ≤ s^n * (8*D)*((s^2)⁻¹*radialTail ‖z‖)
  nlinarith only [he]

#print axioms phase_scale_pos
#print axioms left_phase_eq
#print axioms moment_cap
#print axioms moment_enlarge
#print axioms moment_tail
#print axioms phase_moments

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
