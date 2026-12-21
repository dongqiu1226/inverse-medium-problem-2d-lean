import WFA3Pieces
import WFA3Physical
import Helmholtz.P1S4StaticUse

/-! Lemma 4.7. Both endpoints of each physical propagator
are split into small boxes. The static calculus supplies the
charts for each pair. No estimate for the partition remainder
enters here because the identity is exact on the two cutoffs. -/
noncomputable section
open Set Filter Topology
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual Helmholtz.P1S4Profile Helmholtz.P1S4Moving
open Helmholtz.P1Path Helmholtz.P1S4Reference Helmholtz.P1S4RawProp
open scoped ComplexConjugate
namespace Helmholtz.WFA3

def Located (B : Set Phase) (R l : ℝ) (b : Symbol) : Prop :=
  ∀ p ∈ tsupport (Function.uncurry b), p ∈ B ∧ l ≤ ‖p.2‖ ∧ ‖p‖ ≤ R

structure CutPair (B : Set Phase) (R l : ℝ) where
  out : Symbol
  incoming : Symbol
  ho : Pure out
  hi : Pure incoming
  lo : Located B R l out
  li : Located B R l incoming

structure Medium (m : ℝ → Plane → ℝ) (Φ : Flow) where
  Ψ : ℝ → Flow
  smooth : Smoothing m
  unique : LimitUniqueness m
  trajectory : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z)
  common : Close Ψ Φ

variable {B : Set Phase} {Φ : Flow} {T R l d r : ℝ} {z : Phase}
  {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ}

def CutPair.W (u : CutPair B R l) (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) :=
  physical m u.out u.incoming χ

def Pieces.site {b : Symbol} (F : Pieces b d) (hb : Located B R l b) (i : Fin F.size) :
    Site B R l :=
  ⟨F.center i,(hb _ (F.active i)).1,(hb _ (F.active i)).2.1,(hb _ (F.active i)).2.2⟩

structure Resolution (u : CutPair B R l) (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ)
    (Φ : Flow) (T d : ℝ) where
  outSize : ℕ
  inSize : ℕ
  box : Fin outSize × Fin inSize → Patch B Φ T R l d
  active : ∀ i, (box i).start.pt ∈ tsupport (Function.uncurry u.incoming)
  reconstruct : ∀ h, 0 < h → ∀ t p, u.W m χ h t p = ∑ i, (box i).leg.W h t p



theorem resolve (hc : Calculus) (M : Medium m Φ) (H : Profile χ)
    (u : CutPair B R l) (hT : 0 ≤ T) (hd : 0 < d) :
    Nonempty (Resolution u m χ Φ T d) := by
  obtain ⟨F⟩ := pieces_exist u.ho hd
  obtain ⟨G⟩ := pieces_exist u.hi hd
  let P : Fin F.size × Fin G.size → Patch B Φ T R l d := fun ij =>
    ⟨G.site u.li ij.2, F.site u.lo ij.1,
      hc.leg M.smooth M.unique M.trajectory M.common (F.pure ij.1) (G.pure ij.2)
        H (G.close ij.2) (F.close ij.1) hT hd⟩
  exact ⟨⟨F.size, G.size, P, fun i => G.active i.2,
    fun _ hh t p => physical_sum u.ho u.hi F G m χ hh t p⟩⟩

variable {u : CutPair B R l} (D : Resolution u m χ Φ T d)

theorem Resolution.near_start (hs : near u.incoming z r) :
    ∀ i, dist (D.box i).start.pt z ≤ r := fun i => hs _ (D.active i)

theorem Resolution.side_eq {h : ℝ} (hh : 0 < h) (t : ℝ) (x y : Plane) :
    side (u.W m χ) h t x y = ∑ i, side (D.box i).leg.W h t x y := by
  unfold side
  rw [D.reconstruct h hh,map_sum]

theorem Resolution.hub_eq {h : ℝ} (hh : 0 < h) (t : ℝ) (x y : Plane) :
    hub (u.W m χ) h t x y = ∑ i, hub (D.box i).leg.W h t x y := by
  unfold hub
  rw [D.reconstruct h hh,map_sum]

#print axioms resolve
#print axioms Resolution.near_start
#print axioms Resolution.side_eq
#print axioms Resolution.hub_eq
end Helmholtz.WFA3
end
