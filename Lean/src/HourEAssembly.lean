import HourEFlat
import HourAnnular

/-! main.tex 2096–2148. One angular tail, one small-amplitude cutoff,
one physical map and one upper estimate yield both sharp moduli. -/
noncomputable section
namespace Helmholtz.Simple
open Set MeasureTheory Filter Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.P1S5Flow.Perturb (profileEstimatesE perturb_data two_perturbations PerturbData)
open Helmholtz.Concentration.P1S5Geometry (arcDistance ChordObservation optical_of_chord
  lemma_5_9_affine)
open Helmholtz.Concentration.BTwo.Ge (AffineDisk)
open Helmholtz.Interfaces.RayCompactness (boundaryMeasure)
open Helmholtz.Interfaces.RayForms (boundary_finite)
open Helmholtz.HourD (ClassicalFacts)
set_option maxHeartbeats 2000000

variable {l : ℕ} {B β ε W d D m : ℝ} {H : Radial.Profile} {F : Forward}

theorem perturbationsE_of_chord (c : ClassicalFacts H)
    (h : Acoustic.ForwardProblem (smallClass l β ε) F)
    (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (hB : 1 ≤ B) (hW : 0 < W)
    (hopt : ChordObservation B (smallClass l β ε) F W) :
    PerturbData F l β ε := by
  obtain ⟨W₀,h₀,hp⟩ := profileEstimatesE c (by linarith : 1/2 < B) hm hb hv he h
  refine perturb_data (h₀.trans (le_max_left W₀ W)) ?_ (hp _ (le_max_left _ _))
  intro u hu v hv' k hk
  have h₁ := hopt u hu v hv' k hk
  exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (nonneg_of_mul_nonneg_right ((mismatch_nonneg F u v k).trans h₁) hW))

theorem sharpE_of_chord (c : ClassicalFacts H)
    (h : Acoustic.ForwardProblem (smallClass l β ε) F)
    {p : Parameters m}
    (hm : m = (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (hB : 1 ≤ B) (hW : 0 < W) (hD : 0 < D) (hd : 0 < d)
    (hi : PaperInput (smallClass l β ε) F m p) (ha : AffineDisk)
    (hopt : ChordObservation B (smallClass l β ε) F W) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) →
      PaperOptimal (smallClass l β ε) F energyError K δ D m (c₀/3) p.bandCost p.A
        ((δ/K)^(m/(m+1/2)) + δ^(m+1/2)) ∧
      PaperOptimal (smallClass l β ε) F uniformError K δ D m (c₀/3) p.bandCost p.A
        ((δ/K)^(m/(m+3/2)) + δ^m) := by
  subst m
  letI : IsFiniteMeasure (boundaryMeasure B) := boundary_finite B
  have htail := physical_tail_small c h p.hm hb hv he
  have hpert := two_perturbations (D:=D) p.hm hb hv he hd
    (perturbationsE_of_chord c h p.hm hb hv he hB hW hopt)
  have hconc := lemma_5_9_affine ha hB p.hm hb hv he
  have hopen := optical_of_chord (zero_lt_one.trans_le hB) hW.le hopt
  obtain ⟨c₀,hc,hs⟩ := all_samples p.hm hd hD htail supportCost_pos
    (fun u _ v _ => energy_le_uniform u v) hW hopen hconc hpert
  have hsharp := Moduli.sharp hi hD hd hc hs
  refine ⟨c₀,hc,?_⟩
  filter_upwards [hsharp,eventually_ge_atTop (2:ℝ)] with K hK h₂
  intro δ hδ hδ'
  have hk : 0 < K := by linarith
  have hm : 0 < (l:ℝ)+β := by positivity
  have heq {k : ℝ} (ht : k ∈ Helmholtz.Data.band K) := omega_band_le_single p.hm hb hv he F hδ.le ht
  obtain ⟨hx,hy⟩ := hK δ hδ hδ'
  exact ⟨paper_of_optimal hm hD h₂ hδ (by positivity) (by positivity) hx
      (fun _ ht => (heq ht).1),
    paper_of_optimal hm hD h₂ hδ (by positivity) (by positivity) hy
      (fun _ ht => (heq ht).2)⟩

end Helmholtz.Simple
end
