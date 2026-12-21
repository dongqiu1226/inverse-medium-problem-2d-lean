import WFB3FinishModulus
import FinishCrossSharpSamples
import FinishCrossSharpTails
import FinishB4Consequences

/-!
main.tex 247–282, 2097–2167. Class C.
Extract full-band pairs from the proved physical lower bounds without
assuming the supremum over media is attained. The two measurements can
be represented independently, after the pairs are chosen. In the pure
tail construction the same angular pair works for both spatial norms.
-/
noncomputable section
namespace Helmholtz.Main
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Helmholtz.Data Helmholtz.HourD Helmholtz.P1S5Flow
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Simple (psi2 psiInf)
open Helmholtz.Simple.Diff Helmholtz.Simple.Diff.Regularization
open Helmholtz.Optimality.AngularParity.Disk.LogTail (AxisPlancherel samples)
open Helmholtz2D.Radius (radius radius_ge)
set_option maxHeartbeats 2600000

variable {H : Radial.Profile} {F : Forward} {S : Set Medium} {l : ℕ} {β ε : ℝ}
  {K δ D c U c₀ V φ ψ : ℝ} {u v : Medium} {J : Medium → Medium → ℝ}

def BandMeasurements (K δ : ℝ) (u v : Medium) :=
  ∀ G G' : Forward, ForwardProblem {u} G → ForwardProblem {v} G' →
    let e := fun k => ‖G u k - G' v k‖
    (∀ k ∈ Data.band K, e k ≤ δ) ∧ maximum e (Data.band K) ≤ δ ∧
      IntegrableOn e (Data.band K) ∧ Data.mean e K ≤ δ

theorem Paper.band_measurements (P : Paper F) (facts : ClassicalFacts H)
    (hi : S ⊆ differentiableMedia) (hu : u ∈ S) (hv : v ∈ S)
    (hk : 0 < K) (h : onSet F (Data.band K) δ u v) : BandMeasurements K δ u v := by
  intro G G' hg hg'
  have hiu : ({u} : Set Medium) ⊆ differentiableMedia := singleton_subset_iff.mpr (hi hu)
  have hiv : ({v} : Set Medium) ⊆ differentiableMedia := singleton_subset_iff.mpr (hi hv)
  let e := fun k => ‖G u k - G' v k‖
  have eq (k) (hmem : k ∈ Data.band K) : e k = mismatch F u v k := by
    have hp := (half_pos hk).trans_le hmem.1
    unfold e mismatch
    rw [P.unique _ hiu G hg u (mem_singleton u) k hp,
      P.unique _ hiv G' hg' v (mem_singleton v) k hp]
  have point (k) (hmem : k ∈ Data.band K) : e k ≤ δ := (eq k hmem).trans_le (h k hmem)
  have ha := forward_continuous facts hg (mem_singleton u) (hi hu)
  have hb := forward_continuous facts hg' (mem_singleton v) (hi hv)
  have hc : ContinuousOn e (Data.band K) :=
    (ha.sub hb).norm.mono (fun _ hmem => (half_pos hk).trans_le hmem.1)
  have hm : IntegrableOn e (Data.band K) := hc.integrableOn_compact isCompact_Icc
  refine ⟨point,?_,hm,Data.mean_le hk hm point⟩
  apply csSup_le ((nonempty_Icc.mpr (by linarith : K/2 ≤ K)).image e)
  rintro _ ⟨k,hk,rfl⟩
  exact point k hk

def OptimalPair (S : Set Medium) (J : Medium → Medium → ℝ) (K δ D c c₀ φ ψ : ℝ) :=
  ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ c*φ < J u v ∧
    (Real.exp (-(D*K)) ≤ δ → c₀*ψ < J u v) ∧ BandMeasurements K δ u v

theorem ExactModuli.pair (h : ExactModuli S F J K δ D c U c₀ V φ ψ)
    (P : Paper F) (facts : ClassicalFacts H) (hi : S ⊆ differentiableMedia)
    (hne : S.Nonempty) (hj : ∀ a, J a a = 0)
    (hk : 0 < K) (hd : 0 < δ) (hc : 0 < c) (hφ : 0 < φ) :
    OptimalPair S J K δ D (c/2) (c₀/2) φ ψ := by
  have hn : (Data.band K).Nonempty := nonempty_Icc.mpr (by linarith : K/2 ≤ K)
  have eq : omega S F J (Data.band K) δ = maximumModulus S F J (Data.band K) δ := by
    apply omega_supremum hn (Subset.rfl : Data.band K ⊆ Data.band K)
    intro a ha b hb
    have ha' := forward_continuous facts P.physical (hi ha) (hi ha)
    have hb' := forward_continuous facts P.physical (hi hb) (hi hb)
    exact (ha'.sub hb').norm.mono (fun _ hmem => (half_pos hk).trans_le hmem.1)
  let Ω := omega S F J (Data.band K) δ
  have hl : c*φ ≤ Ω := h.1.1.trans_eq eq.symm
  have hΩ : 0 < Ω := (mul_pos hc hφ).trans_le hl
  have he : ∃ x ∈ errors S J (onSet F (Data.band K) δ), Ω/2 < x := by
    by_contra! ha
    obtain ⟨a,h⟩ := hne
    have hn' : (errors S J (onSet F (Data.band K) δ)).Nonempty :=
      ⟨J a a,a,h,a,h,onSet_self F (Data.band K) hd.le a,rfl⟩
    have hw : Ω ≤ Ω/2 := csSup_le hn' ha
    linarith
  obtain ⟨_,⟨u,hu,v,hv,hdata,rfl⟩,hgt⟩ := he
  refine ⟨u,hu,v,hv,?_,by linarith,?_,P.band_measurements facts hi hu hv hk hdata⟩
  · rintro rfl
    rw [hj] at hgt
    linarith
  intro hfloor
  have hlow : c₀*ψ ≤ Ω := (h.2.2 hfloor _ hn Subset.rfl).1.trans_eq eq.symm
  linarith

theorem Paper.optimal_pairs (P : Paper F) (facts : ClassicalFacts H)
    (hb : 0 < β) (hv : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β) :
    let m := (l:ℝ)+β
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε ≤ η →
      let S := smallClass l β ε
      ForwardProblem S F ∧ ∀ D d : ℝ, 0 < D → 0 < d →
        ∃ c c₀ : ℝ, 0 < c ∧ 0 < c₀ ∧
          ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) →
            OptimalPair S energyError K δ D c c₀
              (psi2 m K δ (radius K δ)) (psi2 m K δ K) ∧
            OptimalPair S uniformError K δ D c c₀
              (psiInf m K δ (radius K δ)) (psiInf m K δ K) := by
  have hl : 1 ≤ l := by exact_mod_cast (by linarith : (1:ℝ) ≤ (l:ℝ))
  obtain ⟨η,hη,h⟩ := P.optimality facts hb hv hm
  refine ⟨η,hη,?_⟩
  intro ε he hε
  have hi := regular_inclusion hl (small_regular (l:=l) (β:=β) (ε:=ε))
  obtain ⟨a,ha,_⟩ := smallClass_distinct hm hb hv he
  obtain ⟨f,hf⟩ := h ε he hε
  refine ⟨f,?_⟩
  intro D d hD hd
  obtain ⟨c,U,c₀,V,hc,_,hc₀,_,est⟩ := hf D d hD hd
  refine ⟨c/2,c₀/2,half_pos hc,half_pos hc₀,?_⟩
  filter_upwards [est,eventually_gt_atTop (0:ℝ)] with K hK hk
  intro δ hδ hsmall
  obtain ⟨h₂,hInf⟩ := hK δ hδ hsmall F f
  have hq := hk.trans_le (radius_ge hk hδ)
  exact ⟨h₂.pair P facts hi ⟨a,ha⟩ (by simp [energyError]) hk hδ hc (by unfold psi2; positivity),
    hInf.pair P facts hi ⟨a,ha⟩ (by simp [uniformError]) hk hδ hc (by unfold psiInf; positivity)⟩

/-- Lines 2097–2101, in both norms simultaneously. No smallness threshold
on ε is necessary for constructing these witnesses. -/
theorem Paper.angular_pair (P : Paper F) (facts : ClassicalFacts H) (hp : AxisPlancherel)
    (hb : 0 < β) (hv : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β) (he : 0 < ε) :
    let m := (l:ℝ)+β
    let S := smallClass l β ε
    ∃ b d : ℝ, 0 < b ∧ 0 < d ∧ ∀ K : ℝ, 2 ≤ K → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ N : ℕ, 1 ≤ N ∧ ∃ u ∈ S, ∃ v ∈ S, u.n = samples N b m false ∧
        v.n = samples N b m true ∧ d*(radius K δ)^(-m) ≤ energyError u v ∧
        (d/supportCost)*(radius K δ)^(-m) ≤ uniformError u v ∧
        BandMeasurements K δ u v := by
  have hl : 1 ≤ l := by exact_mod_cast (by linarith : (1:ℝ) ≤ (l:ℝ))
  have hi := regular_inclusion hl (small_regular (l:=l) (β:=β) (ε:=ε))
  obtain ⟨b,d,hb',hd,_,hh⟩ := lemma_5_8_physical facts hp P.physical one_pos
    (by norm_num : (1:ℝ) < 2) l (by linarith : 2 ≤ (l:ℝ)+β) hb hv he
  refine ⟨b,d,hb',hd,?_⟩
  intro K hk δ hδ ht
  obtain ⟨N,u,v,hN,hu,hv',au,av,hdata,_,hgap⟩ := hh K hk δ hδ ht
  have pu := au.2.2.2.2.2.1 rfl
  have pv := av.2.2.2.2.2.1 rfl
  refine ⟨N,hN,u,pu,v,pv,hu,hv',hgap,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ supportCost_pos,mul_comm (uniformError u v)]
    exact hgap.trans (energy_le_uniform u v)
  exact P.band_measurements facts hi pu pv (by linarith)
    (fun k h => hdata k ⟨by linarith [h.1],h.2⟩)

section Precision
variable {t w : ℝ → ℝ} {m : ℝ} {G : ℝ → Forward}

/-- The quotient limit is stated for the measured modulus itself. -/
theorem modulus_ratio (hm : 0 < m) (ht : ∀ᶠ K in atTop, 0 < t K)
    (hl : Tendsto (fun K => Real.log (1/t K)/K) atTop atTop)
    (h : ∀ᶠ K in atTop, Bracket c U ((radius K (t K))^(-m)) (w K)) :
    Tendsto (fun K => w K / K^(-m)) atTop (𝓝 0) := by
  have hlim (a : ℝ) : Tendsto
      (fun K => a*((radius K (t K))^(-m) / K^(-m))) atTop (𝓝 0) := by
    simpa only [mul_zero] using! (tail_ratio hm ht hl).const_mul a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim c) (hlim U) ?_ ?_
  · filter_upwards [h,eventually_gt_atTop (0:ℝ)] with K hK hk
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hK.1 (Real.rpow_pos_of_pos hk _).le
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with K hK hk
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hK.2 (Real.rpow_pos_of_pos hk _).le

def PreciseBand (S : Set Medium) (G : ℝ → Forward) (J : Medium → Medium → ℝ)
    (t : ℝ → ℝ) (m c U : ℝ) :=
  let X := fun K => maximumModulus S (G K) J (Data.band K) (t K)
  let Y := fun K => modulus S J (onMean (G K) K (t K))
  (∀ᶠ K in atTop, Bracket c U ((radius K (t K))^(-m)) (X K) ∧
      Bracket c U ((radius K (t K))^(-m)) (Y K)) ∧
    Tendsto (fun K => X K / K^(-m)) atTop (𝓝 0) ∧
    Tendsto (fun K => Y K / K^(-m)) atTop (𝓝 0)

theorem precise_band_of_bounds (hm : 0 < m) (ht : ∀ᶠ K in atTop, 0 < t K)
    (hl : Tendsto (fun K => Real.log (1/t K)/K) atTop atTop)
    (h : ∀ᶠ K in atTop,
      Bracket c U ((radius K (t K))^(-m)) (maximumModulus S (G K) J (Data.band K) (t K)) ∧
      Bracket c U ((radius K (t K))^(-m)) (modulus S J (onMean (G K) K (t K)))) :
    PreciseBand S G J t m c U :=
  ⟨h,modulus_ratio hm ht hl (h.mono fun _ hK => hK.1),
    modulus_ratio hm ht hl (h.mono fun _ hK => hK.2)⟩

/-- Line 282. Constants are fixed before the tolerance curve and the
choice of physical representative, which may vary with K. -/
theorem Paper.precise_band (P : Paper F) (facts : ClassicalFacts H)
    (hb : 0 < β) (hv : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β) :
    let m := (l:ℝ)+β
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε ≤ η →
      let S := smallClass l β ε
      ForwardProblem S F ∧ ∃ c U : ℝ, 0 < c ∧ 0 < U ∧
        ∀ t : ℝ → ℝ, (∀ᶠ K in atTop, 0 < t K) →
          Tendsto (fun K => Real.log (1/t K)/K) atTop atTop →
          Tendsto (fun K => radius K (t K)/K) atTop atTop ∧
          ∀ G : ℝ → Forward, (∀ᶠ K in atTop, ForwardProblem S (G K)) →
            PreciseBand S G energyError t m c U ∧ PreciseBand S G uniformError t m c U := by
  let m := (l:ℝ)+β
  have hm₅ : 5 ≤ m := hm
  have hm₀ : 0 < m := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (m+1)
  obtain ⟨η,hη,h⟩ := P.optimality facts hb hv hm
  refine ⟨η,hη,?_⟩
  intro ε he hε
  obtain ⟨f,hf⟩ := h ε he hε
  obtain ⟨c,U,_,_,hc,hU,_,_,est⟩ := hf 1 1 one_pos one_pos
  refine ⟨f,c,U*sharpFactor N,hc,mul_pos hU (sharpFactor_pos N),?_⟩
  intro t ht hl
  refine ⟨cutoff_ratio ht hl,?_⟩
  intro G hg
  have ha : 1/2 ≤ m/(m+1/2) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hb' : 1/2 ≤ m/(m+3/2) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  constructor <;> apply precise_band_of_bounds hm₀ ht hl <;>
    filter_upwards [est,hg,ht,eventually_ge_atTop (2:ℝ),
      hl.eventually (eventually_ge_atTop (1:ℝ))] with K he' hG hd hk hr
  · have hp : K ≤ Real.log (1/t K) := by
      simpa only [one_mul] using (le_div_iff₀ (by linarith : 0 < K)).mp hr
    have he₂ := (he' (t K) hd (high_precision hk hd hp).1 (G K) hG).1
    have hu := tail_compare hN.le hk hd hp ha (by linarith : 1/2 ≤ m+1/2)
    exact ⟨he₂.1.compare hc hU hu,he₂.2.1.compare hc hU hu⟩
  have hp : K ≤ Real.log (1/t K) := by
    simpa only [one_mul] using (le_div_iff₀ (by linarith : 0 < K)).mp hr
  have heInf := (he' (t K) hd (high_precision hk hd hp).1 (G K) hG).2
  have hu := tail_compare hN.le hk hd hp hb' (by linarith : 1/2 ≤ m)
  exact ⟨heInf.1.compare hc hU hu,heInf.2.1.compare hc hU hu⟩
end Precision

#print axioms Paper.band_measurements
#print axioms ExactModuli.pair
#print axioms Paper.optimal_pairs
#print axioms Paper.angular_pair
#print axioms modulus_ratio
#print axioms precise_band_of_bounds
#print axioms Paper.precise_band
end Helmholtz.Main
end
