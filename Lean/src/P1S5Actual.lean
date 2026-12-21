import P1S5Gen
import P1S5Chain
import P1S5Top
import Helmholtz.P1S5Circle

/-!
Class C. Lemma 5.9, source/main.tex 3011–3018, 3072–3081.
The actual array of generator coefficients is periodic and carries
both the derivative relations and continuity up to the required order.
-/
noncomputable section
namespace Helmholtz.P1S5Cone
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair Real Set Function
open Helmholtz.P1S5Flow Helmholtz.P1S5Angular
set_option maxHeartbeats 1000000

variable {h θ m c : ℝ} {r D : ℕ} {G : Plane → ℂ} {z : Plane}

theorem datum_periodic (G : Plane → ℂ) (κ h m : ℝ) (z : Plane) :
    Periodic (datum G κ h m z) (2*π) := by
  intro t
  funext k l
  have hp : Periodic (atPoint (generator G κ h m) k z) (2*π) := by
    intro u
    have hg : generator G κ h m (u+2*π) = generator G κ h m u := by
      funext p
      rw [show u+2*π = u+π+π by ring]
      have he := reverse_generator G κ h m (u+π) (-p)
      rw [neg_neg,reverse_generator G κ h m u p,neg_neg] at he
      exact he
    simp only [atPoint,hg,intercept,cos_add_two_pi,sin_add_two_pi]
  exact periodic_jet hp l t

theorem datum_cont (hG : ConeDecay G c D) (hd : 2*r+3 ≤ D)
    (κ m : ℝ) (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1) :
    CData (datum G κ h m z) r := by
  obtain ⟨_,hg,B,hB,hr⟩ := hG
  intro k l hk
  exact continuous_iff_continuousAt.mpr (fun θ =>
    (component_deriv hg hr hB.le (by omega : 1+2*(k+l)+2 ≤ D) κ m hh hz θ).continuousAt)

theorem datum_chain (hG : ConeDecay G c D) (hd : 2*r+3 ≤ D)
    (κ m : ℝ) (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1) :
    DataChain (datum G κ h m z) r := by
  obtain ⟨_,hg,B,hB,hr⟩ := hG
  intro k l hk θ
  exact component_deriv hg hr hB.le (by omega) κ m hh hz θ

#print axioms datum_periodic
#print axioms datum_cont
#print axioms datum_chain
end Helmholtz.P1S5Cone
end
