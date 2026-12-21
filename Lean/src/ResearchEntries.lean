import BornPairEstimate
import DiskKernelBridge
import NextB
import AngularReconstruction
import NextA
import WFB0UpperNext
import RealBranch
import RealPropagation
import ClosePropagation
import PairRegimes
import RealRay
import RealLocal

/- Conditional entry points. The two groups of priors are alternatives.
   The same forward map must be used by the propagation and wave models. -/
noncomputable section
open Set MeasureTheory Helmholtz.Main
open scoped Real
open Helmholtz.Data Helmholtz.Nontrapping Helmholtz.Acoustic
open Helmholtz.ScatteringPhysical Helmholtz.Continuation.GrafDensity
namespace Helmholtz.Continuation.Original.Sobolev

local instance recoveryAngle : Fact (0 < 2 * π) := ⟨by positivity⟩
local notation "Pt" => Helmholtz.Data.Plane
variable {D Y X Z Q R : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
  {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {datum : ℂ → ℂ → ℂ} {A T : ℝ}

attribute [local instance] Helmholtz.Continuation.GrafDensity.finiteRing
  Helmholtz.Continuation.GrafDensity.finiteDisk

theorem stability_of_resolvent {S : Set Medium} {F : Forward} {k₀ : ℝ}
    (hk : 0 < k₀) (fc : ∀ a ∈ S, ContinuousOn (F a) (Ioi 0))
    (H : ℝ → ℕ → ℂ)
    (cylinder : CylinderFacts H)
    (h0 : OrderZeroLimit H)
    (data : ∀ t : ℝ, 0 < t → ∃ A T B L : ℝ, 0 ≤ A ∧ 0 ≤ T ∧ 0 ≤ B ∧ 0 ≤ L ∧
      ∀ a ∈ S, ∀ datum : ℂ → ℂ → ℂ, datum = H₁ ∨ datum = H₂ →
        ∃ (m : WaveModel D Y X Z Coeff Q R realise datum A T) (M : ℝ → Angle → Coeff),
          ∀ k ≥ t, ResolventAt sourceMeasure fieldMeasure m (M k) H k B L ∧ MemLp (M k) 2 σ ∧
            ∃ v : ℝ → Pt → ℂ, VolumeSolution k a v (volumeCylinder H k) ∧ represents k v (F a k) ∧
              ∀ θ, SameDisk (realise (onAngles (M k) θ)) (fun x => field k v θ (chart.symm x))) 
    {K₀ α : ℝ} (hK : k₀ < K₀) (ha : 0 < α) (hu : α < 1)
    (blocks : RadialBlocks S F) :
    (∀ P M : ℝ, 0 ≤ P → 0 ≤ M →
      (∀ u ∈ S, ∀ v ∈ S, derivativeControl (mediumDifference u v) M) →
      (∀ u ∈ S, ∀ v ∈ S, Integrable (priorDensity 2 (mediumProfile u v))) →
      (∀ u ∈ S, ∀ v ∈ S, (∫ x, priorDensity 2 (mediumProfile u v) x) ≤ P^2) →
      WindowConclusion S F k₀ K₀ α 2 (4/5) 2) ∧
    (∀ P : ℝ, 0 ≤ P →
      (∀ u ∈ S, ∀ v ∈ S, Integrable (priorDensity (5/2) (mediumProfile u v))) →
      (∀ u ∈ S, ∀ v ∈ S, (∫ x, priorDensity (5/2) (mediumProfile u v) x) ≤ P^2) →
      WindowConclusion S F k₀ K₀ α (5/2) (3/4) (3/2)) := by
  have br := physical_volume_data hk fc H cylinder h0 data
  exact ⟨fun _ _ hp hm hf hi hb => delivery_c11 hk hK ha hu hp hm hf hi hb blocks br,
    fun _ hp hi hb => delivery_h52 hk hK ha hu hp hi hb blocks br⟩
end Helmholtz.Continuation.Original.Sobolev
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
open Helmholtz.Concentration.P1S5Geometry (TraceComparison chord_of_traces)
open Helmholtz.P1S5Flow.Perturb (ProfileEstimates perturb_data)
theorem sharp_from_responses {l : ℕ} {β ε B W D d m : ℝ} {F : Forward} {p : Parameters m}
    (hm : m = (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (hB : 1 ≤ B) (hW : 1 ≤ W) (hD : 0 < D) (hd : 0 < d)
    (hi : PaperInput (smallClass l β ε) F m p) (ho : PathOmega) (hc : SmoothContraction) (hvf : SmoothInitialValue)
    {«Π» : ModeEstimate.Projection}
    (recov : ∀ f : Pattern, HasSum (ModeEstimate.grouped «Π» f) f)
    (rotation : ModeEstimate.RotationLaw (smallClass l β ε) F «Π»)
    (disk : ModeEstimate.DiskResponse (smallClass l β ε) F «Π»)
    (waves : ProfileEstimates B (W*(3*W)) F l β ε)
    (traces : TraceComparison B (smallClass l β ε) F W) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K ^ (-d) →
      PaperOptimal (smallClass l β ε) F energyError K δ D m (c / 3) p.bandCost p.A
        ((δ / K) ^ (m / (m + 1 / 2)) + δ ^ (m + 1 / 2)) ∧
      PaperOptimal (smallClass l β ε) F uniformError K δ D m (c / 3) p.bandCost p.A
        ((δ / K) ^ (m / (m + 3 / 2)) + δ ^ m) := by
  have hopt := chord_of_traces (zero_lt_one.trans_le hB) hW traces
  have hw : 1 ≤ W*(3*W) := by nlinarith
  have hmodes := ModeEstimate.modal_of_grouped recov rotation disk
  exact sharp_from_analysis hm hb hv he hB (zero_lt_one.trans_le hw) hD hd hi
    ho hc hvf hmodes (perturb_data hw hopt waves) hopt

/-- Lines 254–277. Use one enlargement of the prior constant for both
norms, all positive tolerances, and both optimality ranges. -/
theorem simple_rates {l : ℕ} {β ε B W D d m : ℝ} {F : Forward} {p : Parameters m}
    (hm : m = (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (hB : 1 ≤ B) (hW : 1 ≤ W) (hD : 0 < D) (hd : 0 < d)
    (hi : AnalyticBounds (smallClass l β ε) F m p) (ho : PathOmega) (hc : SmoothContraction) (hvf : SmoothInitialValue)
    {«Π» : ModeEstimate.Projection}
    (recov : ∀ f : Pattern, HasSum (ModeEstimate.grouped «Π» f) f)
    (rotation : ModeEstimate.RotationLaw (smallClass l β ε) F «Π»)
    (disk : ModeEstimate.DiskResponse (smallClass l β ε) F «Π»)
    (waves : Helmholtz.P1S5Flow.Perturb.FieldFamilies B (W*(3*W)) F l β ε)
    (traces : TraceComparison B (smallClass l β ε) F W) :
    ∃ q : Parameters m,
    (∀ K : ℝ, 2 ≤ K → ∀ u ∈ smallClass l β ε, ∀ v ∈ smallClass l β ε,
      (∀ k ∈ Data.band K,
        energyError u v ≤ q.A * psi2 m K (mismatch F u v k) K ∧
        uniformError u v ≤ q.A * psiInf m K (mismatch F u v k) K) ∧
      ∀ δ : ℝ, 0 < δ → onMean F K δ u v →
        energyError u v ≤ q.bandCost * psi2 m K δ (effectiveRadius K δ) ∧
        uniformError u v ≤ q.bandCost * psiInf m K δ (effectiveRadius K δ)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K ^ (-d) →
      PaperOptimal (smallClass l β ε) F energyError K δ D m (c / 3) q.bandCost q.A
        ((δ / K) ^ (m / (m + 1 / 2)) + δ ^ (m + 1 / 2)) ∧
      PaperOptimal (smallClass l β ε) F uniformError K δ D m (c / 3) q.bandCost q.A
        ((δ / K) ^ (m / (m + 3 / 2)) + δ ^ m) := by
  obtain ⟨q,_,_,_,hq⟩ := physical_input hi
  refine ⟨q,?_,sharp_from_responses hm hb hv he hB hW hD hd hq ho hc hvf
    recov rotation disk (Helmholtz.P1S5Flow.Perturb.profiles_of_chords
      (zero_lt_one.trans_le hB) (by have := zero_lt_one.trans_le hW; positivity)
      (Helmholtz.P1S5Flow.Perturb.responses_of_fields (by rw [← hm]; exact p.hm) waves)) traces⟩
  intro K hK u hu v hv'
  exact ⟨fun k hk => paper_single hq hK hu hv' hk le_rfl,
    fun _ hδ hmean => paper_band hq hK hδ hu hv' hmean⟩
end Helmholtz.Simple
end
