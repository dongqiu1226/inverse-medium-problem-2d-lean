import DeliveryB
import WFB3SharpAssembly

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge.BVP
open Set Metric

/- The unresolved regularity assertion concerns the unique fixed vectors
   themselves. In particular it contains no endpoint or minimization claim. -/
def FixedRegularity : Prop :=
  ∀ {r : ℕ} {M : MetricFamily} (hr : 2 ≤ r) (hM : WindowC (r+1) M)
    (hf : NearFlat (1/1024) M) {z y : Plane} (hz : z ∈ K) (hy : y ∈ K),
    z ≠ y → ∀ w : ℝ → Ball,
    (∀ u : ℝ, ∀ hu : u ∈ Window,
      reset (rhs (NearFlat.small hr hf hM hu) hz hy (w u)) = (w u : Space)) →
    RayC r (fun t u => pos z y (w u) t) ∧
    RayC r (fun t u => momentum (familyAt M u) z y (w u) t)

theorem shooting_of_regular (reg : FixedRegularity) : Shooting := by
  classical
  refine ⟨1/1024, by norm_num, ?_⟩
  intro r hr M hM hf _ z hz y hy hne
  have h0 : (0 : ℝ) ∈ Window := by norm_num [Window]
  let W (u : ℝ) (hu : u ∈ Window) :=
    Classical.choose (fixed_exists (NearFlat.small hr hf hM hu) hz hy)
  let w (u : ℝ) := if hu : u ∈ Window then W u hu else W 0 h0
  have fixed (u : ℝ) (hu : u ∈ Window) :
      reset (rhs (NearFlat.small hr hf hM hu) hz hy (w u)) = (w u : Space) := by
    simp only [w, dif_pos hu]
    exact Classical.choose_spec (fixed_exists (NearFlat.small hr hf hM hu) hz hy)
  obtain ⟨hx,hp⟩ := reg hr hM hf hz hy hne w fixed
  refine ⟨fun t u => pos z y (w u) t,
    fun t u => momentum (familyAt M u) z y (w u) t,hx,hp,?_⟩
  intro u hu
  exact fixed_shot (NearFlat.small hr hf hM hu) hz hy (w u) (fixed u hu)

theorem affine_of_regular (reg : FixedRegularity) : AffineDisk :=
  affine_of_shooting (shooting_of_regular reg)
end Helmholtz.Concentration.BTwo.Ge.BVP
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
theorem sharp_from_fixed_regularity {l : ℕ} {β ε B W D d m : ℝ} {F : Forward} {p : Parameters m}
    (hm : m = (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (hB : 1 ≤ B) (hW : 0 < W) (hD : 0 < D) (hd : 0 < d)
    (hi : PaperInput (smallClass l β ε) F m p) (reg : FixedRegularity)
    (hmodal : ModalInput F l β ε) (hwaves : PerturbData F l β ε)
    (hopt : ChordObservation B (smallClass l β ε) F W) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K ^ (-d) →
      PaperOptimal (smallClass l β ε) F energyError K δ D m (c / 3) p.bandCost p.A
        ((δ / K) ^ (m / (m + 1 / 2)) + δ ^ (m + 1 / 2)) ∧
      PaperOptimal (smallClass l β ε) F uniformError K δ D m (c / 3) p.bandCost p.A
        ((δ / K) ^ (m / (m + 3 / 2)) + δ ^ m) := by
  exact sharp_assembly hm hb hv he hB hW hD hd hi (affine_of_regular reg) hmodal hwaves hopt
end Helmholtz.Simple
end
