import WFB3FinishChord
import HourSharp

/-! A smooth approximation transfers UpperRates. There is no reason
to transfer the intermediate coarse/fine dichotomy across the
threshold. We prove optimality directly from the limiting estimates
and the three families of witnesses. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Regularization
open Set Filter MeasureTheory
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.P1S5Flow
open Helmholtz.Concentration.P1S5Geometry (small_mono ChordObservation
  optical_of_chord lemma_5_9_affine)
open Helmholtz.P1S5Flow.Perturb (two_perturbations)
open Helmholtz.Concentration.BTwo.Ge (AffineDisk)
open Helmholtz.Interfaces.RayCompactness (boundaryMeasure)
open Helmholtz.Interfaces.RayForms (boundary_finite)
set_option maxHeartbeats 2400000

variable {F : Forward} {S : Set Medium} {m K C δ D c : ℝ} {H : Radial.Profile}
  {l : ℕ} {β ε e B W : ℝ}

/-- Only the final constants are used by SharpRates. Choose the same
majorant for the pointwise and mean estimates, before fixing D and d. -/
theorem costs (hm : 5 ≤ m) (hC : 0 < C) :
    ∃ p : Parameters m, C ≤ p.A ∧ C ≤ p.bandCost := by
  obtain ⟨N,hN⟩ := exists_nat_ge (m+1)
  let A := max C (singleCost m 1 1 1 * (2:ℝ)^m)
  have ha : C ≤ A := le_max_left _ _
  let p : Parameters m := {
    C := 1, b := 1, c := 1, B := 1, K₀ := 2, t₀ := 1, A := A, D := 1, a := 1, N := N,
    hm := hm, hC := one_pos, hb := one_pos, hc := one_pos, hB := one_pos,
    hK₀ := le_rfl, ht₀ := one_pos, ht₁ := le_rfl, hA := hC.trans_le ha,
    hD := le_rfl, ha := one_pos, hN := hN, dominates := le_max_right _ _ }
  refine ⟨p,ha,le_trans ?_ (le_max_left _ _)⟩
  change C ≤ A * (1:ℝ)^m
  simpa using ha

def BothCosts (S : Set Medium) (F : Forward) (m C : ℝ) :=
  ∀ K : ℝ, 2 ≤ K → ∀ u ∈ S, ∀ v ∈ S,
    (∀ k ∈ Data.band K,
      energyError u v ≤ C * psi2 m K (mismatch F u v k) K ∧
      uniformError u v ≤ C * psiInf m K (mismatch F u v k) K) ∧
    (∀ δ : ℝ, 0 < δ → onMean F K δ u v →
      energyError u v ≤ C * psi2 m K δ (effectiveRadius K δ) ∧
      uniformError u v ≤ C * psiInf m K δ (effectiveRadius K δ))

theorem limit_optimal {p : Parameters m}
    (hC : 0 < C) (hp : C ≤ p.A) (hp' : C ≤ p.bandCost)
    (h : BothCosts S F m C)
    (hK : 2 ≤ K) (hδ : 0 < δ) (hD : 0 < D) (hc : 0 < c)
    (hi : ∀ a ∈ S, ∀ b ∈ S, IntegrableOn (mismatch F a b) (Data.band K))
    (he : LowerSamples S F energyError m (m/(m+1/2)) (m+1/2) K δ c)
    (hu : LowerSamples S F uniformError m (m/(m+3/2)) m K δ c) :
    Moduli.Optimal S F energyError K δ D m (c/3) p.bandCost p.A
      ((δ/K) ^ (m/(m+1/2)) + δ^(m+1/2)) ∧
    Moduli.Optimal S F uniformError K δ D m (c/3) p.bandCost p.A
      ((δ/K) ^ (m/(m+3/2)) + δ^m) := by
  have hk : 0 < K := by linarith
  have hm : 0 < m := by linarith [p.hm]
  have hq := hk.trans_le (radius_budget hk hδ).1
  have h₀ : 0 < c/3 := by positivity
  constructor
  · refine Moduli.optimal_of_sample hm hK hδ hD h₀ (by positivity) hi ?_ ?_ (lower_witness hc he)
    · intro a ha b hb hmean
      exact ((h K hK a ha b hb).2 δ hδ hmean).1.trans
        (mul_le_mul_of_nonneg_right hp' (by unfold psi2; positivity))
    intro a ha b hb k ht hx
    have ht' := mismatch_nonneg F a b k
    exact ((h K hK a ha b hb).1 k ht).1.trans
      (mul_le_mul hp (psi2_mono p.hm hk ht' hx) (by unfold psi2; positivity) p.hA.le)
  · refine Moduli.optimal_of_sample hm hK hδ hD h₀ (by positivity) hi ?_ ?_ (lower_witness hc hu)
    · intro a ha b hb hmean
      exact ((h K hK a ha b hb).2 δ hδ hmean).2.trans
        (mul_le_mul_of_nonneg_right hp' (by unfold psiInf; positivity))
    intro a ha b hb k ht hx
    have ht' := mismatch_nonneg F a b k
    exact ((h K hK a ha b hb).1 k ht).2.trans
      (mul_le_mul hp (psiInf_mono p.hm hk ht' hx) (by unfold psiInf; positivity) p.hA.le)

theorem sharp_from_chord (c : ClassicalFacts H) (hf : Acoustic.ForwardProblem (smallClass l β ε) F)
    (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < e) (he' : e ≤ ε)
    (hB : 1 ≤ B) (hW : 0 < W) (hch : ChordObservation B (smallClass l β e) F W)
    (ha : AffineDisk) (g : Geometry (smallClass l β ε))
    (hu : UpperRates (smallClass l β ε) F ((l:ℝ)+β)) :
    SharpRates (smallClass l β ε) F ((l:ℝ)+β) := by
  obtain ⟨C,hC,hu⟩ := hu
  obtain ⟨p,hp,hp'⟩ := costs hm hC
  have hsub : smallClass l β e ⊆ smallClass l β ε := fun _ ht => small_mono ht he'
  have hf' : Acoustic.ForwardProblem (smallClass l β e) F :=
    fun a ha => hf a (hsub ha)
  letI : IsFiniteMeasure (boundaryMeasure B) := boundary_finite B
  have htail := physical_tail_small c hf' hm hb hv he
  have hconc := lemma_5_9_affine ha hB hm hb hv he
  have hopen := optical_of_chord (zero_lt_one.trans_le hB) hW.le hch
  obtain ⟨_,_,_,_,_,hreg,_⟩ := g
  refine ⟨p,?_⟩
  intro D d hD hd
  have hpert := two_perturbations (D:=D) hm hb hv he hd
    (perturbationsE_of_chord c hf' hm hb hv he hB hW hch)
  obtain ⟨c₀,hc,hs⟩ := all_samples hm hd hD htail supportCost_pos
    (fun u _ v _ => energy_le_uniform u v) hW hopen hconc hpert
  refine ⟨c₀,hc,?_⟩
  filter_upwards [hs,eventually_ge_atTop (2:ℝ)] with K hs' hk
  intro δ hδ hδ'
  obtain ⟨h₂,h₀⟩ := hs' δ hδ hδ'
  have hi (a : Medium) (ha : a ∈ smallClass l β ε)
      (b : Medium) (hb : b ∈ smallClass l β ε) :
      IntegrableOn (mismatch F a b) (Data.band K) := by
    have hpos : Data.band K ⊆ Ioi 0 := fun _ ht =>
      (show (0:ℝ) < K/2 by linarith).trans_le ht.1
    exact (((forward_continuous c hf ha (hreg _ ha).1).sub
      (forward_continuous c hf hb (hreg _ hb).1)).norm.mono hpos).integrableOn_compact isCompact_Icc
  obtain ⟨hx,hy⟩ := limit_optimal hC hp hp' hu hk hδ hD hc hi
    (h₂.enlargeE hsub) (h₀.enlargeE hsub)
  have hK : 0 < K := by linarith
  have hpos : 0 < (l:ℝ)+β := by positivity
  have ho {k : ℝ} (ht : k ∈ Data.band K) :=
    omega_band_le_single hm hb hv (he.trans_le he') F hδ.le ht
  exact ⟨paper_of_optimal hpos hD hk hδ (by positivity) (by positivity) hx
      (fun _ ht => (ho ht).1),
    paper_of_optimal hpos hD hk hδ (by positivity) (by positivity) hy
      (fun _ ht => (ho ht).2)⟩

#print axioms sharp_from_chord
end Helmholtz.Simple.Diff.Regularization
end
