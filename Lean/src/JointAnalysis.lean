import RealGenerator
import CloseDetection
import CloseGenerator
import CloseLocal
import CloseRegular
import DeliveryCritical

/- Joint assembly with the common Section 4 estimate and one Weyl model.
   Local chart estimates and radial blocks are internal obligations. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Helmholtz.Data Strip
open Helmholtz.Critical Helmholtz.Critical.WFC0
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

namespace WFC1
open Visits Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
def ChartControl {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r p : ℕ} (h : LensData r p) (F : ℝ → DiskOp)
    (A : Op ℂ LocalOp) (q : Bool → Slice ℂ) (S : SphereChart E) : Prop :=
    ∀ j : ℕ, 3 ≤ j → ∀ a : ℝ, 0 < a →
      ∃ D N₀ : ℝ, 0 < D ∧ 1 ≤ N₀ ∧
      ∀ N : ℝ, N₀ ≤ N → ∀ k ∈ Icc (N^2) (N^j), ∀ x y,
      ∀ n : ℕ, (n+1)%2 = 1 → n+1 < 2*r →
      ‖readTerm (diskModel h.model) N k (F k) n x
        (offAxis (diskModel h.model) k (F k) A (q false) (q true) y)‖ ≤ D*N^(-a) ∧
      ∀ rev, ChartPieces h F A q S N k x y n rev (D*N^(-a))
end WFC1

theorem instability_from_charts
    {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ (Waves arc))
    {F : ℝ → DiskOp} {B : ℂ → ℂ} (lee : LeeFlow (Phase ℂ))
    {e : OrthonormalBasis (Fin 2) ℝ ℂ}
    {A : Op ℂ (Act (Waves area))} {P D : CompOp ℂ (Act (Waves area))}
    {ε : ℝ} {T : Forward} (he : 0 < ε)
    (w : WeylBounds e A P D)
    (hw : ∀ K : Mask ℂ, Realizes volume (density nearDiagonal) K → WeylTest coordinates K A)
    (pairing : UncutPairing A) (rules : ProductRules A P D)
    (hB : Hankel.Outgoing B) (hj : Normalized B) (hu : Fundamental B)
    (hf : ∀ k : ℝ, 1 ≤ k →
      Represents area (F k) (radial coordinates k⁻¹ B) ∧ GPSDirect k⁻¹ (F k))
    (hfree : ∀ k : ℝ, 1 ≤ k → FreeSourceLaw k (F k))
    (hT : Acoustic.ForwardProblem {n | small actual ε n} T)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (charts : ∀ q : ℕ, 2 ≤ (q:ℝ) → ∀ {p : ℕ} (h : LensData (q^2) p),
      ∃ (W : Op ℂ LocalOp) (s : Bool → Slice ℂ) (U : WFC1.SphereChart E),
        WFC1.ChartControl h F W s U)
    (hcont : ∀ p, small actual ε p → ContinuousOn (T p) (Ioi 0))
    (radial : ∀ S : Set Medium, actual.free ∈ S →
      (∀ n ∈ S, small actual ε n ∧ rays actual 5 n) →
      IsCompact (actual.contrast '' S) → Nonempty (Helmholtz.Main.RadialBlocks S T)) :
    Conclusion ε T ∧ ∀ p θ : ℝ, 0 < p → 0 < θ → Corollary ε p θ T := by
  obtain ⟨hp,hd⟩ := pairing.model rules
  have ai := w.analytic hw hp hd hB hj hu hf hfree
  refine critical_and_fixed basis lee he ai hT ?_ ?_
  · intro q hq p h
    obtain ⟨W,s,U,data⟩ := charts q hq h
    exact ⟨W,s,WFC1.window_of_chart h F W s U (fun k hk => (hf k hk).2) data⟩
  · intro S h0 hs hc
    obtain ⟨r⟩ := radial S h0 hs hc
    exact Band.radial_detection r (fun p hp' m hm =>
      ((hcont p (hs p hp').1).sub (hcont m (hs m hm).1)).norm)

end Helmholtz.Instability.P1HS.Cone
end

noncomputable section
namespace Helmholtz.Simple

open Helmholtz.Data Helmholtz.P1S5Flow Filter MeasureTheory
open Helmholtz.P1S5Flow.Perturb (PerturbData two_perturbations)
open Helmholtz.Concentration.BTwo.Ge (AffineDisk)
open Helmholtz.Concentration.P1S5Geometry (ChordObservation optical_of_chord)
open Helmholtz.Concentration.Angular (signedPolar PolarData polar_input)
open scoped Topology
set_option maxHeartbeats 1500000
open Helmholtz.Concentration.BTwo.Ge.BVP (FixedRegularity affine_of_regular)

open Helmholtz.Concentration.BTwo.Ge.BVP
theorem sharp_from_analysis {l : ℕ} {β ε B W D d m : ℝ} {F : Forward} {p : Parameters m}
    (hm : m = (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (hB : 1 ≤ B) (hW : 0 < W) (hD : 0 < D) (hd : 0 < d)
    (hi : PaperInput (smallClass l β ε) F m p) (ho : PathOmega) (hc : SmoothContraction) (hvf : SmoothInitialValue)
    (hmodal : ModalInput F l β ε) (hwaves : PerturbData F l β ε)
    (hopt : ChordObservation B (smallClass l β ε) F W) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K ^ (-d) →
      PaperOptimal (smallClass l β ε) F energyError K δ D m (c / 3) p.bandCost p.A
        ((δ / K) ^ (m / (m + 1 / 2)) + δ ^ (m + 1 / 2)) ∧
      PaperOptimal (smallClass l β ε) F uniformError K δ D m (c / 3) p.bandCost p.A
        ((δ / K) ^ (m / (m + 3 / 2)) + δ ^ m) := by
  exact sharp_from_fixed_regularity hm hb hv he hB hW hD hd hi
    (regularity ho hc hvf) hmodal hwaves hopt
end Helmholtz.Simple
end
