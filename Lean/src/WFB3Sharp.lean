import Helmholtz.SimpleExamples
import P1S5Affine59
import P1S5AdjointTests
import WFB3NormBridge

/-!
Conditional Theorem 1.2 on the physical Hölder ball. The samples,
support inequality, phase construction and finiteness of the observation
measure are proved internally. The remaining analytical inputs are
displayed explicitly. Nothing here certifies their applicability.
-/
noncomputable section
namespace Helmholtz.Simple
open Helmholtz.Data Helmholtz.P1S5Flow Filter MeasureTheory
open Helmholtz.Concentration.BTwo.Ge (AffineDisk)
open Helmholtz.Concentration.P1S5Geometry (arcDistance lemma_5_9_affine)
open Helmholtz.Interfaces.RayCompactness (boundaryMeasure)
open Helmholtz.Interfaces.RayForms (boundary_finite)
open scoped Topology

theorem sharp_physical {l : ℕ} {β ε B W D d m : ℝ} {F : Forward} {p : Parameters m}
    (hm : m = (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (hB : 1 ≤ B) (hW : 0 < W) (hD : 0 < D) (hd : 0 < d)
    (hi : PaperInput (smallClass l β ε) F m p) (ha : AffineDisk)
    (hpolar : PolarInput (smallClass l β ε) F m)
    (hwaves : TwoPerturbations (smallClass l β ε) F m D d)
    (hopt : OpticalUpper (boundaryMeasure B) (smallClass l β ε) F twoSize (arcDistance B) W) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K ^ (-d) →
      Moduli.Optimal (smallClass l β ε) F energyError K δ D m (c / 3) p.bandCost p.A
        ((δ / K) ^ (m / (m + 1 / 2)) + δ ^ (m + 1 / 2)) ∧
      Moduli.Optimal (smallClass l β ε) F uniformError K δ D m (c / 3) p.bandCost p.A
        ((δ / K) ^ (m / (m + 3 / 2)) + δ ^ m) := by
  subst m
  let : IsFiniteMeasure (boundaryMeasure B) := boundary_finite B
  have hconc := lemma_5_9_affine ha hB p.hm hb hv he
  have ht := paperTail_of_polar p.hm hpolar
  obtain ⟨c,hc,hs⟩ := all_samples p.hm hd hD ht supportCost_pos
    (fun a _ b _ => energy_le_uniform a b) hW hopt hconc hwaves
  exact ⟨c,hc,Moduli.sharp hi hD hd hc hs⟩

#print axioms sharp_physical
end Helmholtz.Simple
end
