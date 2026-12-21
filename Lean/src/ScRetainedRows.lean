import ScInsertionCap

/-!
Lemma 4.8, lines 1240–1245. The support of an inserted
input row is independent of the Fourier vector used to test
the operator. L² errors are measured on the entire plane.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


structure Atom (h L R δ D M : ℝ) (a : Plane → ℂ) (β : Plane → ℝ) (U : Plane → ℂ) : Prop where
  compact : ∀ y, L < ‖y‖ → U y = 0
  size : rowCap U (D*(h⁻¹)^2)
  product : ∃ p : Plane → ℂ, Integrable p ∧ insideBall h R p ∧
    spectralL1 p ≤ D*h^(-M) ∧ expanded h δ p β ∧ ∀ y, U y = a y * incomingRow p y

structure EnlargedCut (R : ℝ) (β : Plane → ℝ) : Prop where
  cont : Continuous β
  compact : HasCompactSupport β
  bounded : ∀ ξ, 0 ≤ β ξ ∧ β ξ ≤ 1
  support : ∀ ξ, R < ‖ξ‖ → β ξ = 0

def atomCap (L R D : ℝ) := bandArea R*(D*bandArea L)

variable {a : Plane → ℂ} {δ L R M H D : ℝ}

theorem insert_one (fw : ForwardCompact) (inv : InverseL1 physicalFrame)
    (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a) (hd : 0 < δ)
    (hl : 0 ≤ L) (hr : 0 ≤ R) (hD : 0 < D) (hH : 0 ≤ H) (hM : 0 < M) :
    ∃ A : ℝ, 0 < A ∧ ∀ β : Plane → ℝ, EnlargedCut R β →
      ∀ h, 0 < h → ∀ U : Plane → ℂ, Atom h L R δ D H a β U →
      ∃ u : Signal, Integrable (inserted h β u) ∧
        MemLp (incomingRow (inserted h β u)) 2 volume ∧
        rowCap (incomingRow (inserted h β u)) (atomCap L R D*(h⁻¹)^3) ∧
        rowSize (fun y ↦ U y - incomingRow (inserted h β u) y) (A*h^M) := by
  obtain ⟨A,hA,h⟩ := inserted_rapid fw inv ha hk hd hr hD hH hM
  refine ⟨A,hA,?_⟩
  intro β hb h' hh U hU
  obtain ⟨p,hp,hb',hm,he,heq⟩ := hU.product
  obtain ⟨_,u,hu⟩ := atom_signal ha.continuous hk hp
  have hu' : ∀ᵐ x : Plane, u x = conj (U x) := by
    filter_upwards [hu] with x hx
    rw [hx,heq,conjugateAtom]
  have hba := band_area_nn hl
  have hn := signal_bound (by positivity : 0 ≤ D*(h'⁻¹)^2*bandArea L)
    (controlled_support hl (by positivity) hU.size hU.compact) hu'
  rw [mul_right_comm D] at hn
  obtain ⟨P,hP,_⟩ := scaled_exists physicalFrame
    (Complex.continuous_ofReal.comp hb.cont).measurable zero_le_one
    (fun ξ ↦ by
      rw [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb.bounded ξ).1]
      exact (hb.bounded ξ).2)
  obtain ⟨hi,_,hv⟩ := inserted_values inv hh hb.cont hb.compact (A := P) hP u
  refine ⟨u,hi,hv,inserted_cap hh hr hb.cont hb.compact hb.bounded hb.support hn,?_⟩
  simp_rw [heq]
  exact h β hb.cont hb.compact hb.bounded P hP h' hh p hp hb' hm he u hu

#print axioms insert_one

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
