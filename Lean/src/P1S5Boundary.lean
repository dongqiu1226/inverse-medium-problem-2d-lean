import P1S5ExteriorLaw
import P1S5Steep
import P1S5Reality
import Helmholtz.P1S5TraceSigns

/-!
Class C. Lemma 5.9, source/main.tex 3131–3157, 3197–3206.
Only the angular sign of the generator itself and of its first J−1
intercept derivatives is required from the exterior trace argument.
All angular derivatives, flow identities and size estimates follow.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.P1S5Cone Helmholtz.P1ChordArea
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair Real Set
set_option maxHeartbeats 1350000

def Boundary (G : Plane → ℂ) (κ m c : ℝ) (J : ℕ) :=
  ∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ = 1/3 → c < |z 0| → ∀ k < J,
    Spectrum (side z) (atPoint (generator G κ h m) k z)

variable {G : Plane → ℂ} {J D : ℕ} {h c κ m B C : ℝ} {z : Plane}
    {U V : ListField}

theorem Boundary.data (hb : Boundary G κ m c J) (hG : ConeDecay G c D)
    (hd : 2*(3*J)+J+4 ≤ D) (hh : h ∈ Ioc 0 1) (hz : ‖z‖ = 1/3) (he : c < |z 0|) :
    DataSide (side z) J (datum G κ h m z) := by
  intro k hk l hl
  have hz' : ‖z‖ ≤ 1 := by linarith
  have hc := datum_cont hG (r:=3*J+1) (by omega) κ m hh hz'
  have hf := datum_chain hG (r:=3*J+1) (by omega) κ m hh hz'
  let u := fun l t => datum G κ h m z t k l
  have hp (i : ℕ) : Function.Periodic (u i) (2*π) := by
    intro t
    unfold u
    rw [datum_periodic G κ h m z t]
  have hs : Spectrum (side z) (u l) := by
    induction l with
    | zero =>
      have hu := hb h hh z hz he k hk
      simpa only [u,datum,component,iteratedDeriv_zero] using hu
    | succ l ih =>
      exact (ih (by omega)).derivative (hp l) (hc k (l+1) (by omega)) (hf k l (by omega))
  exact hs.signed (hp l) (hp (l+1)) (hc k (l+1) (by omega)) (hf k l (by omega))

theorem boundary_law (hb : Boundary G κ m c J) (hG : ConeDecay G c D)
    (hd : 2*(3*J)+J+4 ≤ D) (hu : Built G κ m B J left U) (hv : Built G κ m C J right V) :
    OutsideLaw G κ m c J U V :=
  outside_law hu hv (fun _ hh _ hz he => hb.data hG hd hh hz he)

theorem exterior_oblique (hb : Boundary G κ m c J) (hG : ConeDecay G c D)
    (hd : 2*(3*J)+J+4 ≤ D) (hc : c < 1/32) (hu : Built G κ m B J left U)
    (hv : Built G κ m C J right V) (hB : 0 ≤ B) (hC : 0 ≤ C) (E : Set Plane) :
    Oblique J E 1 (m-5/2) (phase U) (phase V) :=
  built_oblique hG hd hc hu hv hB hC (boundary_law hb hG hd hu hv) E

#print axioms Boundary.data
#print axioms boundary_law
#print axioms exterior_oblique
end Helmholtz.P1S5Flow
end
