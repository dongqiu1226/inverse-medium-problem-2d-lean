import P1S5Compact
import Helmholtz.P1S5Closure
import Helmholtz.P1RayInput

/-!
Class C, Lemma 5.5, source/main.tex 1629–1685.
Use the compact C⁴ closure of the actual family. The remaining
hypotheses are geometric and analytic, with no compact coercivity
or Fourier multiplier estimate among them.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Prior MeasureTheory Set
set_option maxHeartbeats 1500000

theorem simple_compact_ray {S : Set Medium} (hne : S.Nonempty) (hs : SimpleFamily S)
    {b : ℝ} {u : Rays} {τ : ExitTimes} {J : Medium → Contrast → InData b}
    (hrep : RayRepresentation S b u τ J) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hp : ∀ n ∈ S, PolarData n b u τ C R) :
    ∃ K : ℝ, 0 < K ∧ ∀ n ∈ S, ∀ v : Contrast, Supported v →
      negativeHalf v ^ 2 ≤ K * (‖J n v‖^2 + ‖down v‖^2) := by
  obtain ⟨c,U,B,hc,hu,hb,hn⟩ := regular_prior hs hne
  exact compact_ray hrep hc hu hb hn hC hR hp

theorem ray_input_of_polar_data {S : Set Medium} (hne : S.Nonempty)
    (hs : SimpleFamily S) {r b : ℝ} (hr : 1 < r) (hrb : r < b)
    {u : Rays} {τ : ExitTimes} (hrays : OpticalRays S b u τ)
    (J : Medium → Contrast → InData b)
    (hrep : RayRepresentation (range (media hs)) b u τ J)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hp : ∀ n ∈ S, PolarData n b u τ C R)
    (N : Param S → Test r → State) (G : Param S → Test 1 → OutData b)
    (hcont : ∀ i : Test r, Continuous (fun a => N a i))
    (hforw : ∀ i : Test r, Continuous (fun a => J (media hs a) i.val))
    (hpair : ∀ a, ∀ v : Contrast, Supported v → ∀ i : Test r,
      inner ℝ (down v) (N a i) = inner ℝ (J (media hs a) v) (J (media hs a) i.val))
    (hreg : ∀ a, ∀ z ∈ Limits, (∀ i, inner ℝ z (N a i) = 0) →
      ∃ v : Contrast, Supported v ∧ down v = z ∧ InHOne v)
    (hd : ∀ a, TangentialControl (G a))
    (hadj : ∀ a, ∃ V : Set (OutData b), Dense V ∧ ∀ g ∈ V, ∃ h : InData b,
      ∀ i : Test 1, inner ℝ (G a i) g = inner ℝ (J (media hs a) i.val) h)
    (hgeom : ∀ a, GeometricVariation b (media hs a) (G a)) :
    RayInput S b u τ J := by
  have hS : RayRepresentation S b u τ J := fun n hn => hrep n (covers hs hn)
  obtain ⟨c,U,B,hc,hu,hb,hn⟩ := regular_prior hs hne
  obtain ⟨L,E,hL,hE,h⟩ := compact_uniform hS hc hu hb hn hC hR hp
  letI : MetricSpace (Param S) := TopologicalSpace.metrizableSpaceMetric _
  letI : CompactSpace (Param S) := isCompact_iff_compactSpace.mp (compact_family hs)
  exact ray_input_of_geometric_estimates hne hr hrb (media hs) (covers hs) J N G
    hs hrays hrep hL.le hE.le h hcont hforw hpair hreg hd hadj hgeom

#print axioms simple_compact_ray
#print axioms ray_input_of_polar_data
end Helmholtz.Interfaces.RayForms
end
