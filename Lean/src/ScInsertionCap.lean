import ScInsertRapid

/-!
Lemma 4.8, lines 1240–1245. Uniform row bounds after
a smooth Fourier insertion and the L² cost of dropping
an individual propagation that misses its target.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


variable {h L B D : ℝ} {u : Signal} {β : Plane → ℝ} {U : Plane → ℂ}

theorem band_area_nn (hl : 0 ≤ L) : 0 ≤ bandArea L :=
  mul_nonneg hl (Real.sqrt_nonneg _)

theorem controlled_support (hl : 0 ≤ L) (hb : 0 ≤ B) (hu : rowCap U B)
    (hs : ∀ y, L < ‖y‖ → U y = 0) :
    rowSize U (B*bandArea L) := by
  have hd := disk_square hb hl
  have hf : (fun x ↦ ‖U x‖^2) ≤ᵐ[volume] (fun x ↦ ‖diskMajorant B L x‖^2) := by
    filter_upwards with y
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (disk_bound hu.2 hs y).trans (le_abs_self _)
  have hi := hd.1.2.mono_nonneg (hu.1.norm.pow 2)
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hf
  exact ⟨⟨hu.1,hi⟩,(integral_mono_ae hi hd.1.2 hf).trans hd.2⟩

theorem signal_bound (hb : 0 ≤ B) (hu : rowSize U B)
    (hs : ∀ᵐ y : Plane, u y = conj (U y)) :
    ‖u‖ ≤ B := by
  apply le_of_sq_le_sq _ hb
  rw [signal_energy]
  refine le_trans ?_ hu.2
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [hs] with y he
  rw [he,Complex.norm_conj]

theorem inserted_cap (hh : 0 < h) (hl : 0 ≤ L)
    (hc : Continuous β) (hk : HasCompactSupport β)
    (hb : ∀ ξ, 0 ≤ β ξ ∧ β ξ ≤ 1) (hz : ∀ ξ, L < ‖ξ‖ → β ξ = 0)
    (hu : ‖u‖ ≤ D*(h⁻¹)^2) :
    rowCap (incomingRow (inserted h β u)) (bandArea L*D*(h⁻¹)^3) := by
  have hm := spectrum_of_test hh hc hk u
  have hp : Integrable (inserted h β u) := hm.norm.mono'
    (Complex.continuous_conj.comp_aestronglyMeasurable hm.aestronglyMeasurable)
    (by filter_upwards with ξ; simp [inserted])
  refine ⟨(incoming_cont (p := inserted h β u) hp).aestronglyMeasurable,?_⟩
  intro y
  refine (row_bound (p := inserted h β u) hp y).trans ?_
  simp only [inserted,Complex.norm_conj]
  refine (spectral_mass hh zero_le_one hl hc hk
    (fun ξ ↦ (abs_of_nonneg (hb ξ).1).le.trans (hb ξ).2) hz u).trans ?_
  have hba := band_area_nn hl
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring)

theorem enlarge_row_cap (hu : rowCap U B) (h : B ≤ D) : rowCap U D :=
  ⟨hu.1,fun x ↦ (hu.2 x).trans h⟩

theorem enlarge_row_size (hu : rowSize U B) (hb : 0 ≤ B) (h : B ≤ D) :
    rowSize U D := ⟨hu.1,hu.2.trans (pow_le_pow_left₀ hb h 2)⟩

#print axioms band_area_nn
#print axioms controlled_support
#print axioms signal_bound
#print axioms inserted_cap
#print axioms enlarge_row_cap
#print axioms enlarge_row_size

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
