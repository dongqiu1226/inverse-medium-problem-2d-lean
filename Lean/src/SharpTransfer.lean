import SharpPrior
noncomputable section
namespace Helmholtz.Simple.Diff.LowerAudit
open Set Filter MeasureTheory
open Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.HourD (ClassicalFacts forward_continuous)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Main (SimpleStability)
open Helmholtz.Simple.Diff.Regularization (BothCosts SimpleLimits costs regular_inclusion)
set_option maxHeartbeats 3500000

/-- The supremum need not be attained. Extract a full-band pair with a
third of the lower bound, using the literal maximum condition. -/
theorem sample_of_maximum {S : Set Medium} {F : Forward} {J : Medium → Medium → ℝ}
    {K δ a Z : ℝ} (hs : S.Nonempty) (hk : 0 < K) (hd : 0 < δ)
    (ha : 0 < a) (hz : 0 < Z)
    (cont : ∀ u ∈ S, ∀ v ∈ S, ContinuousOn (mismatch F u v) (Data.band K))
    (low : a*Z ≤ modulus S J (fun u v => maximum (mismatch F u v) (Data.band K) ≤ δ)) :
    Moduli.exampleAt S F J K δ (a/3*Z) := by
  have hi : (Data.band K).Nonempty := nonempty_Icc.mpr (by linarith : K/2 ≤ K)
  rw [← omega_supremum hi Subset.rfl cont δ J] at low
  obtain ⟨u,hu⟩ := hs
  have ne : (errors S J (onSet F (Data.band K) δ)).Nonempty :=
    ⟨J u u,u,hu,u,hu,onSet_self _ _ hd.le u,rfl⟩
  have lt : a/3*Z < omega S F J (Data.band K) δ :=
    (mul_lt_mul_of_pos_right (by linarith : a/3 < a) hz).trans_le low
  obtain ⟨_,⟨x,hx,y,hy,h,rfl⟩,hxy⟩ := exists_lt_of_lt_csSup ne lt
  exact ⟨x,hx,y,hy,h,hxy.le⟩

/-- Fix the upper constants before D and d. The lower witnesses are
obtained at the requested tolerance, with the same G on the entire band. -/
theorem sharp_of_prior {H : Radial.Profile} {l : ℕ} {β ε C : ℝ} {G : Forward}
    (c : ClassicalFacts H) (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1)
    (he : 0 < ε) (g : ForwardProblem (smallClass l β ε) G) (hC : 0 < C)
    (h : BothCosts (smallClass l β ε) G ((l:ℝ)+β) C)
    (opt : ∀ D d : ℝ, 0 < D → 0 < d → OptimalRates l β ε D d) :
    SharpRates (smallClass l β ε) G ((l:ℝ)+β) := by
  let S := smallClass l β ε
  let m := (l:ℝ)+β
  obtain ⟨p,hp,hp'⟩ := costs hm hC
  obtain ⟨u,hu,_⟩ := smallClass_distinct hm hb hv he
  have hs : S.Nonempty := ⟨u,hu⟩
  have hℓ : 1 ≤ l := by exact_mod_cast (by linarith : (1:ℝ) ≤ (l:ℝ))
  have hreg := regular_inclusion hℓ (show S ⊆ regular l β ε from small_regular)
  refine ⟨p,?_⟩
  intro D d hD hd
  obtain ⟨a,_,ha,_,low⟩ := opt D d hD hd
  refine ⟨a,ha,?_⟩
  filter_upwards [low,eventually_ge_atTop (2:ℝ)] with K hlow hK
  intro δ hδ hδ'
  have hk : 0 < K := by linarith
  have hm' : 0 < m := by unfold m; positivity
  have hq := hk.trans_le (radius_budget hk hδ).1
  have pos : Data.band K ⊆ Ioi (0:ℝ) := fun _ hx => (half_pos hk).trans_le hx.1
  have cont (x : Medium) (hx : x ∈ S) (y : Medium) (hy : y ∈ S) :
      ContinuousOn (mismatch G x y) (Data.band K) :=
    ((forward_continuous c g hx (hreg hx)).sub (forward_continuous c g hy (hreg hy))).norm.mono pos
  have hi : ∀ x ∈ S, ∀ y ∈ S, IntegrableOn (mismatch G x y) (Data.band K) :=
    fun x hx y hy => (cont x hx y hy).integrableOn_compact isCompact_Icc
  obtain ⟨h₂,h₀⟩ := hlow δ hδ hδ' G g
  have mono {k : ℝ} (ht : k ∈ Data.band K) := omega_band_le_single hm hb hv he G hδ.le ht
  have sam₂ := sample_of_maximum hs hk hδ ha
    (show 0 < psi2 m K δ (effectiveRadius K δ) by unfold psi2; positivity) cont h₂.1
  have sam₀ := sample_of_maximum hs hk hδ ha
    (show 0 < psiInf m K δ (effectiveRadius K δ) by unfold psiInf; positivity) cont h₀.1
  constructor
  · refine paper_of_optimal hm' hD hK hδ (by positivity) (by positivity) ?_
      (fun _ ht => (mono ht).1)
    refine Moduli.optimal_of_sample hm' hK hδ hD (by positivity) (by positivity) hi ?_ ?_ sam₂
    · intro x hx y hy hmean
      exact ((h K hK x hx y hy).2 δ hδ hmean).1.trans
        (mul_le_mul_of_nonneg_right hp' (by unfold psi2; positivity))
    intro x hx y hy k ht he'
    have hnn := mismatch_nonneg G x y k
    exact ((h K hK x hx y hy).1 k ht).1.trans
      (mul_le_mul hp (psi2_mono hm hk hnn he') (by unfold psi2; positivity) p.hA.le)
  refine paper_of_optimal hm' hD hK hδ (by positivity) (by positivity) ?_
    (fun _ ht => (mono ht).2)
  refine Moduli.optimal_of_sample hm' hK hδ hD (by positivity) (by positivity) hi ?_ ?_ sam₀
  · intro x hx y hy hmean
    exact ((h K hK x hx y hy).2 δ hδ hmean).2.trans
      (mul_le_mul_of_nonneg_right hp' (by unfold psiInf; positivity))
  intro x hx y hy k ht he'
  have hnn := mismatch_nonneg G x y k
  exact ((h K hK x hx y hy).1 k ht).2.trans
    (mul_le_mul hp (psiInf_mono hm hk hnn he') (by unfold psiInf; positivity) p.hA.le)

def AllUpper (F : Forward) : Prop :=
  ∀ (j : ℕ) (β : ℝ), 0 < β → β ≤ 1 → 5 ≤ (j:ℝ)+β →
    ∀ (S : Set Medium) (M : ℝ), 0 ≤ M → S ⊆ regular j β M → SimpleLimits S →
    UpperRates S F ((j:ℝ)+β) ∧
      (∀ K : ℝ, 2 ≤ K → ∀ a ∈ S, ∀ b ∈ S, onMean F K 0 a b → a = b) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ G : Forward, ForwardProblem S G →
        BothCosts S G ((j:ℝ)+β) C

/-- This construction uses only the upper clause and the independent
physical lower estimates. No optimality input is required. -/
theorem sharp_from_upper {H : Radial.Profile} {F : Forward}
    (c : ClassicalFacts H) (up : AllUpper F)
    (low : ∃ η : ℝ, 0 < η ∧ ∀ (j : ℕ) (β ε : ℝ), 0 < β → β ≤ 1 →
      5 ≤ (j:ℝ)+β → 0 < ε → ε ≤ η →
      SimpleFamily (smallClass j β ε) ∧ ForwardProblem (smallClass j β ε) F ∧
      ∀ D b : ℝ, 0 < D → 0 < b → LowerRates j β ε D b) :
    SimpleStability F ∧ SharpPrior F := by
  have prior : SharpPrior F := by
    obtain ⟨η,hη,h⟩ := low
    refine ⟨min η (1/2),lt_min hη (by norm_num),min_le_right _ _,?_⟩
    intro j β ε hb hv hm he hh
    obtain ⟨hη',hhalf⟩ := le_min_iff.mp hh
    have hsmall : ε < 1 := by linarith
    obtain ⟨hs,hf,lower⟩ := h j β ε hb hv hm he hη'
    have upper := (up j β hb hv hm (smallClass j β ε) ε he.le small_regular hs.2).1
    exact ⟨hs,hf,paper_image hsmall,fun _ hn => paper_unique hsmall hn,upper,
      fun D b hD hd => full_brackets c hm hb hv he hf upper (lower D b hD hd)⟩
  refine ⟨?_,prior⟩
  obtain ⟨η,hη,_,h⟩ := prior
  intro j β hb hv hm
  refine ⟨up j β hb hv hm,η,hη,?_⟩
  intro ε he hh
  obtain ⟨hs,hf,_,_,upper,opt⟩ := h j β ε hb hv hm he hh
  obtain ⟨C,hC,hcost⟩ := (up j β hb hv hm (smallClass j β ε) ε he.le small_regular hs.2).2.2
  have rates (G : Forward) (g : ForwardProblem (smallClass j β ε) G) :=
    sharp_of_prior c hm hb hv he g hC (hcost G g) opt
  exact ⟨hs.2,upper,rates F hf,rates⟩

#print axioms sharp_from_upper
end Helmholtz.Simple.Diff.LowerAudit
end

