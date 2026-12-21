import P1S5TraceRelation
import P1S5NegativeInput
import P1S5EnergyHalf
import P1S5FirstMetric

/-!
Class C. Lemma 5.9, source/main.tex 3030–3067, 3102–3112.
The constructed split phases solve the full eikonal equation to
order J. The proof uses the coefficientwise transport equation
and the opposite Fourier projections of the same actual data.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000
open Helmholtz.Concentration.MetricPair

open Helmholtz.P1S5Cone

variable {G : Plane → ℂ} {κ h m B c : ℝ} {J n D : ℕ} {F : Family}
    {U : ListField} {z : Plane}

theorem Built.trace_conjugate (hu : Built G κ m B J F U) (hf : MapsSpatial F)
    (he : Equivariant F) (hl : Local F) (hi : ∀ a x, F a (reflect (F a x)) = reflect x)
    (ha : SData z (datum G κ h m) (3*J)) (hh : h ∈ Ioc 0 1) (hz : ‖z‖ < 1)
    (hn : n ≤ J) (t : ℝ) :
    traceC (inputJet U h J) z t n = conj (spatialEnergy (phase U h) n z t) := by
  have hx : ∀ᶠ u in 𝓝 z, ∀ θ, Match J (inputJet U h J u θ) (jet (negative U h) u θ) :=
    (unit_event hz).mono (fun u h => hu.input_match hh h)
  rw [trace_match (fun _ _ => rfl) hx hn]
  apply energy_star (fun _ _ => rfl) (fun _ _ => rfl)
    (fun j hj => (hu.spatial_positive hf ha hh hz hj 0).1) _ hn t
  filter_upwards [unit_event hz] with y hy
  intro j hj θ
  simpa only [iteratedDeriv_zero] using hu.reality he hl hi hh hy hj (q:=0) (by omega) θ

theorem Built.energy_flat (hu : Built G κ m B J F U) (hf : EnergyMap F)
    (he : Equivariant F) (hl : Local F) (hi : ∀ a x, F a (reflect (F a x)) = reflect x)
    (hg : ConeDecay G c D) (hd : 2*(3*J+2)+4 ≤ D)
    (hh : h ∈ Ioc 0 1) (hz : ‖z‖ < 1) (hn : n ≤ J) (t : ℝ) :
    spatialEnergy (phase U h) n z t = (metric U h n z:ℂ) := by
  have ha := datum_spatial hg hd hh hz κ m
  obtain ⟨hr,ho⟩ := datum_regular hg hd hh hz κ m
  have hx := hu.input_regular hf.1 ha hh hz
  have ht {j : ℕ} (hj : j ≤ J) := hu.trace_conjugate hf.1 he hl hi ha hh hz hj
  have hy : ∀ᶠ u in 𝓝 z, ∀ θ,
      Match J (act F (datum G κ h m) (inputJet U h J) u θ) (jet (phase U h) u θ) :=
    (unit_event hz).mono (fun u h => hu.output_match he hl hh h)
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    by_cases hn' : n = 0
    · subst n
      rw [metric_base,Complex.ofReal_one]
      exact energy_zero (fun _ => rfl) _
    have hfl : FlatC (inputJet U h J) z n := by
      intro i hj θ
      have hJ := hj.le.trans hn
      rw [ht hJ θ,ht hJ 0,ih i hj hJ θ,ih i hj hJ 0]
    have hreal (θ : ℝ) :
        spatialEnergy (phase U h) n z θ = conj (spatialEnergy (phase U h) n z θ) :=
      (trace_match (fun _ _ => rfl) hy hn θ).symm.trans
        ((hf.2.2 hr ho hx hn hfl n le_rfl θ).trans (ht hn θ))
    have hp := nonnegative_energy (Φ:=phase U h) (fun _ _ => rfl)
      (fun j hj v => (hu.spatial_positive hf.1 ha hh hz hj v).2) hn (by omega)
    rw [hp.constant hreal t,metric]
    exact Complex.ext rfl (by
      have h₀ := congrArg Complex.im (hreal 0)
      simp only [Complex.conj_im] at h₀
      rw [Complex.ofReal_im]
      linarith)

theorem Built.eikonal (hu : Built G κ m B J F U) (hf : EnergyMap F)
    (he : Equivariant F) (hl : Local F) (hi : ∀ a x, F a (reflect (F a x)) = reflect x)
    (hg : ConeDecay G c D) (hd : 2*(3*J+2)+4 ≤ D) (hh : h ∈ Ioc 0 1) :
    Eikonal (metric U h) (phase U h) J := by
  intro j hj y hy t
  have hy' : ‖y‖ < 1 := lt_trans (mem_ball_zero_iff.mp hy) (by norm_num)
  exact hu.energy_flat hf he hl hi hg hd hh hy' hj t

#print axioms Built.trace_conjugate
#print axioms Built.energy_flat
#print axioms Built.eikonal
end Helmholtz.P1S5Flow
end
