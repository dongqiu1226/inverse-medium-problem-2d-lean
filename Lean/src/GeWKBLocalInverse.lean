import GeWKBInvertible

/-!
Lemma 5.2, lines 1499–1502. Classification A/C.
Only the ordinary finite-dimensional local inverse theorem is used.
The inverses vary with the chosen point. This is not a uniform
estimate for a parameter family of inverses.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

open Helmholtz.Concentration.BTwo.Ge (NearC axis)

theorem inverse_four {F : Coordinates → Plane} {p : Coordinates}
    {L : Coordinates ≃L[ℝ] Plane}
    (hc : ContDiffAt ℝ 4 F p) (hd : HasFDerivAt F (L : Coordinates →L[ℝ] Plane) p) :
    ∃ Q : Back, NearC 4 Q (F p) ∧
      (∀ᶠ u in 𝓝 p, Q (F u) = u) ∧ ∀ᶠ x in 𝓝 (F p), F (Q x) = x := by
  have hh : HasStrictFDerivAt F (L : Coordinates →L[ℝ] Plane) p :=
    hc.hasStrictFDerivAt' hd (by norm_num)
  let Q := hh.localInverse F L p
  have hq : ContDiffAt ℝ 4 Q (F p) :=
    hc.to_localInverse hd (by norm_num)
  exact ⟨Q,hq.eventually (by norm_num),hh.eventually_left_inverse,
    hh.eventually_right_inverse⟩

variable {n : ScalarField} {X : ChartMap} {s θ : ℝ}

theorem PolarRays.inverse (h : PolarRays n X s θ) (hv : angular X s θ ≠ 0)
    (hc : ChartC 4 X s θ) :
    ∃ Q : Back, BackChart X Q s θ ∧ ∀ᶠ z in 𝓝 (X s θ), X (Q z).1 (Q z).2 = z := by
  obtain ⟨L,hL⟩ := polar_equiv h hv
  obtain ⟨Q,hQ,hleft,hright⟩ := inverse_four hc.at_point hL
  exact ⟨Q,⟨hQ,hleft⟩,hright⟩

#print axioms inverse_four
#print axioms PolarRays.inverse
end Helmholtz.Paper.WKB
end
