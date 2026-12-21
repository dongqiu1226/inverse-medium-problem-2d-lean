import P1S5SignLaw
import P1S5EnergyHalf
import P1S5NegativeInput

/-!
Class C. Lemma 5.9, source/main.tex 3131–3157.
Extend spectral one-sidedness to open exterior strips and compare
negative jets in a full spatial neighborhood. Fixing a single
companion there is necessary before differentiating the identity.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000
open Helmholtz.Concentration.MetricPair
open Helmholtz.P1S5Cone

variable {G : Plane → ℂ} {κ h m B c b : ℝ} {J n q D N : ℕ} {F : Family}
    {U : ListField} {z : Plane} {A : Set Plane}

open Helmholtz.P1S5Slice Helmholtz.P1ChordArea
variable {C : ℝ} {V : ListField}

theorem strip_spectrum (hg : ConeDecay G c D) (hc : 0 < c)
    (hd : 2*J+4 ≤ D) (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1) (he : c < |z 0|)
    (κ m : ℝ) : ∀ k < J, Spectrum (side z) (atPoint (generator G κ h m) k z) := by
  intro k hk l hl
  obtain ⟨s,hs,hsn⟩ := forbidden_sign hc he hl
  have hn : s = 1 ∨ s = -1 := hs.imp And.left And.left
  have hu : (fun t => datum G κ h m z t k 0) = atPoint (generator G κ h m) k z := by
    funext t
    simp only [datum,component,iteratedDeriv_zero]
  have ht := datum_cont hg (r:=J) (by omega) κ m hh (z:=z) (by linarith) k 0 (by omega)
  rw [hu] at ht
  refine coeff_zero ht ?_ hn hsn (k:=k) ?_ ?_
  · intro t
    simp only [← hu,datum_periodic G κ h m z t]
  · intro t
    simp only [← hu,turn_data,turn]
  intro hp
  rw [angular_formula hg.2.1 (by omega) hh.1,
    weighted_row hg hc hs (by omega) (by omega) hh.1 hp,mul_zero]

theorem strip_data (hG : ConeDecay G c D) (hc : 0 < c)
    (hd : 2*(3*J)+J+4 ≤ D) (hh : h ∈ Ioc 0 1) (hz' : ‖z‖ ≤ 1) (he : c < |z 0|)
    (κ m : ℝ) : DataSide (side z) J (datum G κ h m z) := by
  intro k hk l hl
  have hp' := datum_cont hG (r:=3*J+1) (by omega) κ m hh hz'
  have hf := datum_chain hG (r:=3*J+1) (by omega) κ m hh hz'
  let u := fun l t => datum G κ h m z t k l
  have hp (i : ℕ) : Function.Periodic (u i) (2*π) := by
    intro t
    unfold u
    rw [datum_periodic G κ h m z t]
  have hs : Spectrum (side z) (u l) := by
    induction l with
    | zero =>
      have hu := strip_spectrum hG hc (J:=J) (by omega) hh hz' he κ m k hk
      simpa only [u,datum,component,iteratedDeriv_zero] using hu
    | succ l ih =>
      exact (ih (by omega)).derivative (hp l) (hp' k (l+1) (by omega)) (hf k l (by omega))
  exact hs.signed (hp l) (hp (l+1)) (hp' k (l+1) (by omega)) (hf k l (by omega))

theorem companion_local (z : Plane) : Local (companion z) := by
  unfold companion
  split
  · exact forward_local.bar
  exact inverse_local

theorem companion_energy (z : Plane) : EnergyMap (companion z) := by
  unfold companion
  split
  · exact action_energy.bar
  exact inverse_energy

theorem strip_companion (hu : Built G κ m B J left U) (hv : Built G κ m C J right V)
    (hg : ConeDecay G c D) (hc : 0 < c) (hd : 2*(3*J)+J+4 ≤ D)
    (hh : h ∈ Ioc 0 1) (hz : ‖z‖ < 1) (he : c < |z 0|) :
    ∀ᶠ y in 𝓝 z, ∀ θ, Match J
      (act (companion z) (datum G κ h m) (inputJet V h J) y θ)
      (jet (negative U h) y θ) := by
  have h₀ : ContinuousAt (fun y : Plane => y 0) z := by fun_prop
  have hk : ∀ᶠ y in 𝓝 z, companion z = companion y := by
    rcases lt_or_gt_of_ne (abs_pos.mp (hc.trans he)) with ht|ht
    · filter_upwards [h₀.eventually (gt_mem_nhds ht)] with y hy
      simp only [companion,if_pos ht,if_pos hy]
    filter_upwards [h₀.eventually (lt_mem_nhds ht)] with y hy
    simp only [companion,if_neg ht.not_gt,if_neg (not_lt_of_ge (le_of_lt hy))]
  filter_upwards [hk,unit_event hz,h₀.abs.eventually (lt_mem_nhds he)] with y hy hy' hy''
  intro θ
  rw [hy]
  have hs := strip_data hg hc hd hh hy' hy'' κ m
  have ha := transport_solves hs (hv.solves turn_right right_local hh hy')
  have hb := (Solves.unique left_local (hu.solves turn_left left_local hh hy') ha θ).1
  have hj := (hv.input_match hh hy' θ).map (companion_local y) (datum G κ h m y θ)
  intro j hj' l hl
  exact (hj j hj' l hl).trans (hb j hj' l hl).symm

#print axioms strip_spectrum
#print axioms strip_data
#print axioms companion_local
#print axioms companion_energy
#print axioms strip_companion
end Helmholtz.P1S5Flow
end
