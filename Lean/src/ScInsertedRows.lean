import ScAnnularPair

/-!
Lemmas 4.7–4.8. Right composition by a compact
frequency cutoff on an actual L² kernel row. The spectrum
uses the negative phase because the row is an input.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def inserted (h : ℝ) (β : Plane → ℝ) (u : Signal) (ξ : Plane) :=
  conj (filterSpectrum β h u ξ)

variable {h : ℝ} {β : Plane → ℝ} {A : ℝ → Op}

theorem spectrum_of_test (hh : 0 < h) (hc : Continuous β) (hk : HasCompactSupport β)
    (u : Signal) : Integrable (filterSpectrum β h u) := by
  have hs : HasCompactSupport (complexSymbol β) := by
    refine (show IsCompact (tsupport β) from hk).of_isClosed_subset
      isClosed_closure (closure_mono ?_)
    intro ξ hξ hh'
    exact hξ (by simp [complexSymbol,hh'])
  exact compact_product ((Complex.continuous_ofReal.comp hc).comp
    (show Continuous (scaled h) by unfold scaled; fun_prop))
    (scaled_compact hs hh) (physicalFrame u)

theorem represented_filter (inv : InverseL1 physicalFrame)
    (hh : 0 < h) (ha : Acts physicalFrame A (complexSymbol β))
    {u : Signal} (hs : Integrable (filterSpectrum β h u)) :
    ∀ᵐ x : Plane, A h u x = inverseIntegral (filterSpectrum β h u) x := by
  have hx : (fun ξ ↦ physicalFrame (A h u) ξ) =ᵐ[volume] filterSpectrum β h u := ha h hh u
  filter_upwards [inv _ (hs.congr hx.symm)] with x he
  exact he.trans (inverse_congr hx x)

theorem inserted_values (inv : InverseL1 physicalFrame)
    (hh : 0 < h) (hc : Continuous β) (hk : HasCompactSupport β)
    (ha : Acts physicalFrame A (complexSymbol β)) (u : Signal) :
    Integrable (inserted h β u) ∧
    (∀ᵐ x : Plane, incomingRow (inserted h β u) x = conj (A h u x)) ∧
    MemLp (incomingRow (inserted h β u)) 2 volume := by
  have hi := spectrum_of_test hh hc hk u
  have hp : Integrable (inserted h β u) := hi.norm.mono'
    (Complex.continuous_conj.comp_aestronglyMeasurable hi.aestronglyMeasurable)
    (by filter_upwards with ξ; simp [inserted])
  have he : ∀ᵐ x : Plane, incomingRow (inserted h β u) x = conj (A h u x) := by
    filter_upwards [represented_filter inv hh ha hi] with x hx
    rw [hx,inverseIntegral,← integral_conj]
    simp only [incomingRow,inserted,map_mul]
  refine ⟨hp,he,(Lp.memLp (A h u)).mono (incoming_cont hp).aestronglyMeasurable ?_⟩
  filter_upwards [he] with x hx
  rw [hx,Complex.norm_conj]

theorem inserted_test (inv : InverseL1 physicalFrame)
    (hh : 0 < h) (hc : Continuous β) (hk : HasCompactSupport β)
    (ha : Acts physicalFrame A (complexSymbol β)) (u f : Signal) :
    (∫ x, incomingRow (inserted h β u) x * f x) =
      ∫ x, conj (u x) * A h f x := by
  have hsym : SymmetricMap (A h) :=
    symmetric_multiplier (Φ := physical) (m := shellSymbol β h)
      (ha h hh) (fun ξ ↦ Complex.conj_ofReal _)
  calc
    _ = inner ℂ (A h u) f := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(inserted_values inv hh hc hk ha u).2.1] with x hx
      change _ = f x * conj (A h u x)
      rw [hx,mul_comm]
    _ = _ := by
      rw [hsym,L2.inner_def]
      apply integral_congr_ae
      filter_upwards with x
      exact mul_comm _ _

theorem symbol_location (u : Signal) (β : Plane → ℝ) (h : ℝ) {ξ : Plane}
    (he : inserted h β u ξ ≠ 0) : scaled h ξ ∈ tsupport β := by
  apply subset_closure
  intro hz
  exact he (by simp [inserted,filterSpectrum,hz])

#print axioms spectrum_of_test
#print axioms represented_filter
#print axioms inserted_values
#print axioms inserted_test
#print axioms symbol_location

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
