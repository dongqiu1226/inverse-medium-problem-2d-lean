import ScAtomCases

/-!
Paper 4.8, lines 1234–1237. A separated left symbol
a(y)b(η) is multiplication by a after b(hD). Its adjoint
is inserted on the right of a propagator.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial
open ContinuousLinearMap


def rightRow (h : ℝ) (a b : Plane → ℝ) (u : Signal) (y : Plane) :=
  (a y:ℂ) * incomingRow (inserted h b u) y

def padded (δ : ℝ) (b β : Plane → ℝ) : Prop :=
  ∀ η ∈ tsupport b, ∀ ξ : Plane, dist ξ η < δ → β ξ = 1

variable {h L R D δ : ℝ} {a b β : Plane → ℝ} {M : Op}
variable {P : ℝ → Op} {u : Signal}

theorem right_test (inv : InverseL1 physicalFrame)
    (hh : 0 < h) (hc : Continuous b) (hk : HasCompactSupport b)
    (hP : Acts physicalFrame P (complexSymbol b)) (hm : spatial a M)
    (u f : Signal) :
    (∫ y, rightRow h a b u y * f y) =
      ∫ z, conj (u z) * P h (M f) z := by
  rw [← inserted_test inv hh hc hk hP u (M f)]
  apply integral_congr_ae
  filter_upwards [hm f] with y hy
  rw [hy,rightRow]
  ring

theorem right_adjoint (hh : 0 < h)
    (hP : Acts physicalFrame P (complexSymbol b)) (hm : spatial a M) :
    adjoint (M.comp (P h)) = (P h).comp M := by
  have hs : SymmetricMap (P h) :=
    symmetric_multiplier (Φ := physical) (m := shellSymbol b h)
      (hP h hh) (fun ξ ↦ Complex.conj_ofReal _)
  ext f : 1
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have hx (g : Signal) :
      inner ℂ g (adjoint (M.comp (P h)) f - ((P h).comp M) f) = 0 := by
    rw [inner_sub_right,adjoint_inner_right,comp_apply,comp_apply,spatial_symmetric hm,
      hs,sub_self]
  exact hx _

theorem right_exact (inv : InverseL1 physicalFrame)
    (hh : 0 < h) (hc : Continuous b) (hk : HasCompactSupport b)
    (hP : Acts physicalFrame P (complexSymbol b)) (hm : spatial a M)
    (u f : Signal) :
    (∫ y, rightRow h a b u y * f y) = inner ℂ u (adjoint (M.comp (P h)) f) := by
  rw [right_test inv hh hc hk hP hm,right_adjoint hh hP hm,comp_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards with y
  exact mul_comm _ _


theorem right_atom (hh : 0 < h) (hr : 0 ≤ R)
    (hb : EnlargedCut R b) (hz : ∀ y, L < ‖y‖ → a y = 0) (hpad : padded δ b β)
    (hu : ‖u‖ ≤ D*(h⁻¹)^2) (hc : rowCap (rightRow h a b u) (D*(h⁻¹)^2)) :
    Atom h L R δ (D + bandArea R*D) 3 (complexSymbol a) β (rightRow h a b u) := by
  have hp : 0 ≤ D := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hu) (by positivity)
  have harea := band_area_nn hr
  have hm := spectrum_of_test hh hb.cont hb.compact u
  have hi : Integrable (inserted h b u) := hm.norm.mono'
    (Complex.continuous_conj.comp_aestronglyMeasurable hm.aestronglyMeasurable)
    (by filter_upwards with ξ; simp [inserted])
  refine ⟨fun y hy ↦ by simp [rightRow,hz y hy],
    enlarge_row_cap hc (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg harea hp)) (sq_nonneg _)),
    inserted h b u,hi,?_,?_,?_,fun _ ↦ rfl⟩
  · intro η he
    by_contra! h
    exact he (by simp [inserted,filterSpectrum,hb.support _ h])
  · unfold spectralL1
    simp only [inserted,Complex.norm_conj]
    have ht := spectral_mass hh zero_le_one hr hb.cont hb.compact
      (fun ξ ↦ (abs_of_nonneg (hb.bounded ξ).1).le.trans (hb.bounded ξ).2) hb.support u
    refine ht.trans ?_
    rw [Real.rpow_neg hh.le,Real.rpow_ofNat]
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    calc
      _ = bandArea R * D * (h^3)⁻¹ := by rw [inv_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp) (by positivity)
  intro ξ η he
  exact hpad _ (symbol_location u b h he) _

#print axioms right_test
#print axioms right_adjoint
#print axioms right_exact
#print axioms right_atom

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
