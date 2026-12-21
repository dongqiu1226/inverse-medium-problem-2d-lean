import WFA3Expand
import WFA3BoxSum

/-! Lemma 4.7. Build all Cartesian triples from independent lists
of localized spectral and causal legs. Empty lists are allowed.
No integrability of the inner or outer spatial integral is assumed. -/
noncomputable section
open Set MeasureTheory Filter Topology
open Helmholtz.Nontrapping Helmholtz.P1Path Helmholtz.P1S4Reference
open Helmholtz.P1S4Actual Helmholtz.P1S4RawProp
namespace Helmholtz.WFA3

structure Site (B : Set Phase) (R l : ℝ) where
  pt : Phase
  mem : pt ∈ B
  floor : l ≤ ‖pt.2‖
  bound : ‖pt‖ ≤ R

structure Patch (B : Set Phase) (Φ : Flow) (T R l d : ℝ) where
  start : Site B R l
  stop : Site B R l
  leg : PhysicalLeg T d Φ start.pt stop.pt

variable {Z B : Set Phase} {Φ : Flow} {T R l d r : ℝ} {z : Phase}

def triple (hz : z ∈ Z) (L J N : Patch B Φ T R l d)
    (hL : dist L.start.pt z ≤ r) (hN : dist N.start.pt z ≤ r) :
    PhysicalBox Z B Φ T R l d r where
  z := z
  active := hz
  w := ![L.start.pt,L.stop.pt,J.start.pt,J.stop.pt,N.start.pt,N.stop.pt]
  compact := by
    intro i
    fin_cases i
    · exact L.start.mem
    · exact L.stop.mem
    · exact J.start.mem
    · exact J.stop.mem
    · exact N.start.mem
    · exact N.stop.mem
  momentum := by
    intro i
    fin_cases i
    · exact L.start.floor
    · exact L.stop.floor
    · exact J.start.floor
    · exact J.stop.floor
    · exact N.start.floor
    · exact N.stop.floor
  radius := by
    intro i
    fin_cases i
    · exact L.start.bound
    · exact L.stop.bound
    · exact J.start.bound
    · exact J.stop.bound
    · exact N.start.bound
    · exact N.stop.bound
  output₁ := hL
  output₂ := hN
  first := L.leg
  second := J.leg
  third := N.leg

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
variable (L : ι → Patch B Φ T R l d) (J : κ → Patch B Φ T R l d)
    (N : ν → Patch B Φ T R l d)

def product (h : ℝ) (x : Plane) (t : Times) (w : ℂ) (q v : Plane → ℂ) :=
  w * P1S4Integral.term
    (fun u => ∑ i, side (L i).leg.W h (-(t 0)) x u)
    (fun y => ∑ k, side (N k).leg.W h (-(t 2)) x y)
    (fun u y => ∑ j, hub (J j).leg.W h (t 1) u y) q v

def boxes (hz : z ∈ Z) (hL : ∀ i, dist (L i).start.pt z ≤ r)
    (hN : ∀ k, dist (N k).start.pt z ≤ r) (a : ν × ι × κ) :=
  triple hz (L a.2.1) (J a.2.2) (N a.1) (hL a.2.1) (hN a.1)

theorem expand_product (hz : z ∈ Z) (hL : ∀ i, dist (L i).start.pt z ≤ r)
    (hN : ∀ k, dist (N k).start.pt z ≤ r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (x : Plane) (t : Times) (w : ℂ) (q v : Plane → ℂ),
    Test q → Test v → product L J N h x t w q v =
      ∑ a, (boxes L J N hz hL hN a).term h x t w q v := by
  filter_upwards [eventually_all.mpr fun i => (L i).leg.joint,
    eventually_all.mpr fun j => (J j).leg.joint,
    eventually_all.mpr fun k => (N k).leg.joint] with h hl hj hn x t w q v hq hv
  exact expand_term (L := fun i => side (L i).leg.W h (-(t 0)) x)
    (K := fun j => hub (J j).leg.W h (t 1))
    (N := fun k => side (N k).leg.W h (-(t 2)) x)
    (fun i => (hl i).side_cont continuous_const continuous_const continuous_id)
    (fun j => (hj j).hub_cont continuous_const continuous_fst continuous_snd)
    (fun k => (hn k).side_cont continuous_const continuous_const continuous_id) hq hv w

#print axioms triple
#print axioms expand_product
end Helmholtz.WFA3
end
