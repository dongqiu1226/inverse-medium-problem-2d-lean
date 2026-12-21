import P1S5Strip
import P1S5EikonalAll

/-!
Class C. Lemma 5.9, source/main.tex 3131–3157.
A one-sided generator relates the two negative jets throughout
a neighborhood of an exterior point. Its ordinary flow preserves
the energy since the lower energy coefficients are already flat.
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

variable {C : ℝ} {V : ListField}

theorem Built.input_energy (hu : Built G κ m B J F U) (hf : EnergyMap F)
    (he : Equivariant F) (hl : Local F) (hi : ∀ a x, F a (reflect (F a x)) = reflect x)
    (hg : ConeDecay G c D) (hd : 2*(3*J+2)+4 ≤ D)
    (hh : h ∈ Ioc 0 1) (hz : ‖z‖ < 1) (hn : n ≤ J) (t : ℝ) :
    traceC (inputJet U h J) z t n = (metric U h n z:ℂ) := by
  have ha := datum_spatial hg hd hh hz κ m
  rw [hu.trace_conjugate hf.1 he hl hi ha hh hz hn,
    hu.energy_flat hf he hl hi hg hd hh hz hn,Complex.conj_ofReal]

theorem strip_equal (hu : Built G κ m B J left U) (hv : Built G κ m C J right V)
    (hg : ConeDecay G c D) (hc : 0 < c) (hd : 7*J+10 ≤ D)
    (hh : h ∈ Ioc 0 1) (hz : ‖z‖ < 1) (he : c < |z 0|) (hn : n ≤ J) :
    metric U h n z = metric V h n z := by
  have hd' : 2*(3*J+2)+4 ≤ D := by omega
  have ha := datum_spatial hg hd' hh hz κ m
  obtain ⟨hr,ho⟩ := datum_regular hg hd' hh hz κ m
  have hx := hv.input_regular pair_inverse_energy.1 ha hh hz
  have ht {j : ℕ} (hj : j ≤ J) :=
    hv.input_energy pair_inverse_energy turn_right right_local right_involves hg hd' hh hz hj
  have hf : FlatC (inputJet V h J) z J := by
    intro i hi θ
    rw [ht hi.le θ,ht hi.le 0]
  have hm := strip_companion hu hv hg hc (by omega) hh hz he
  have hu' : ∀ᶠ y in 𝓝 z, ∀ θ, Match J (inputJet U h J y θ) (jet (negative U h) y θ) :=
    (unit_event hz).mono (fun _ hy => hu.input_match hh hy)
  apply Complex.ofReal_injective
  rw [← hu.input_energy pair_energy turn_left left_local left_involves hg hd' hh hz hn 0,
    trace_match (fun _ _ => rfl) hu' hn,← trace_match (fun _ _ => rfl) hm hn,
    (companion_energy z).2.2 hr ho hx le_rfl hf n hn 0,ht hn 0]

#print axioms Built.input_energy
#print axioms strip_equal
end Helmholtz.P1S5Flow
end
