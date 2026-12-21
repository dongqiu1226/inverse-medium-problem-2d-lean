import P1S5Paper59
import P1AffineEndpoint

/-!
Class C. Lemma 5.9, source/main.tex 2084–2094, 3005–3231.
Use one classical affine endpoint result, for both the inner
Taylor comparison and the outer geodesic construction.
-/
noncomputable section
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation Set Metric Filter MeasureTheory
open Helmholtz.P1S5Flow
open scoped Topology NNReal ENNReal ContDiff
set_option maxHeartbeats 1400000


open Helmholtz.Simple (PaperConcentration)
open Helmholtz.Interfaces.RayCompactness (boundaryMeasure)
open Helmholtz.Concentration.BTwo.Ge (AffineDisk simple_of_affine)

theorem lemma_5_9_affine (ha : AffineDisk) {B e β : ℝ} {l : ℕ}
    (hb : 1 ≤ B) (hm : 5 ≤ (l:ℝ)+β) (hβ : 0 < β) (hv : β ≤ 1) (he : 0 < e) :
    PaperConcentration (boundaryMeasure B) (smallClass l β e) twoSize
      (arcDistance B) ((l:ℝ)+β) :=
  lemma_5_9 (simple_of_affine ha) hb hm hβ hv he

#print axioms lemma_5_9_affine
end Helmholtz.Concentration.P1S5Geometry
end
