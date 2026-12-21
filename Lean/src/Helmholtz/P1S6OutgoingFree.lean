import Helmholtz.P1S6RadialIntegrable
import Helmholtz.P1S6EmissionRapid
import Helmholtz.P1S6Medium
import Helmholtz.P1S6OutgoingBasic

/-! Lemma 6.2, lines 2310–2332. Class C. Exclusion of arbitrary compact incoming symbols for free outgoing fields with sources supported on the inner disk. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone

open Hankel
variable {t : ℕ → ℝ} {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ} {B : ℂ → ℂ}

abbrev LocalOp := Waves area →L[ℂ] Waves area
def sourceCut := pointwise area (shading coordinates)

theorem free_incoming {A : Op ℂ LocalOp} {F : ℕ → LocalOp}
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1)
    (hk : Realizes volume (density χ) K) (hr : 2*π*χ.rOut ≤ 1/32)
    (hw : WeylTest coordinates K A) (hB : Outgoing B) (hu : Fundamental B)
    (hf : ∀ i, Represents area (F i) (radial coordinates (t i) B))
    {a : Slice ℂ} (ha : ContDiff ℝ ∞ a) (hs : Active a) (r : ℕ) :
    Small t r (fun i => realOp (cutOp K A) (t i) a ∘L (F i ∘L sourceCut)) := by
  have hg := hB.uniform (E:=ℂ) ht ht'
  obtain ⟨C,hC,h⟩ := packet_uniform (fixed ha hs.compact) (fun _ => hs)
    hg (shield_cont χ) (shield_compact χ hr) (shield_radius χ hr) ht r
  refine ⟨cost area * C,Eventually.of_forall fun i => ?_⟩
  dsimp only
  rw [real_cut,mul_assoc]
  exact (op_bound (mul_nonneg hC (pow_pos (ht i) r).le) disk_dense coord_embed coord_area
    (shade_support coordinates) (pointwise_embed _ _) hs ha.continuous (ht i) hk hr
    (hg.1 i).continuous (exact_away B (t i)) (radial_integrable_full hu (ht i)) (hf i)
    (hw (t i) (ht i) a ha hs.compact) (h i)).2

#print axioms free_incoming
end Cone
end Helmholtz.Instability.P1HS

