import SharpTransfer
noncomputable section
namespace Helmholtz.Simple.Diff.LowerAudit
open Set Filter MeasureTheory
open Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.HourD (ClassicalFacts forward_continuous)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Simple.Diff.Regularization (Agrees regular_inclusion differentiableMedia)
set_option maxHeartbeats 3500000

/-- Choose the physical pair before choosing the solution representative,
the frequency subset or the mean versus pointwise data test. -/
def CommonSample (S : Set Medium) (J : Medium → Medium → ℝ) (K δ D L L' : ℝ) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, L ≤ J x y ∧ (Real.exp (-(D*K)) ≤ δ → L' ≤ J x y) ∧
    ∀ G : Forward, ForwardProblem S G →
      onSet G (Data.band K) δ x y ∧ onMean G K δ x y ∧
      ∀ I : Set ℝ, I.Nonempty → I ⊆ Data.band K → maximum (mismatch G x y) I ≤ δ

theorem TwoSided.common {S : Set Medium} {F : Forward} {J : Medium → Medium → ℝ}
    {K δ D a z w U V : ℝ} (hs : S.Nonempty) (hk : 0 < K) (hd : 0 < δ)
    (ha : 0 < a) (hz : 0 < z) (hw : 0 < w)
    (cont : ∀ x ∈ S, ∀ y ∈ S, ContinuousOn (mismatch F x y) (Data.band K))
    (unique : ∀ G : Forward, ForwardProblem S G → Agrees S F G)
    (h : TwoSided S F J K δ D (a*z) U (a*w) V) :
    CommonSample S J K δ D (a/3*z) (a/3*w) := by
  let t := if Real.exp (-(D*K)) ≤ δ then max z w else z
  have ht : z ≤ t := by unfold t; split <;> simp
  have low : a*t ≤ modulus S J (fun x y => maximum (mismatch F x y) (Data.band K) ≤ δ) := by
    unfold t
    split
    · rename_i he
      have ne : (Data.band K).Nonempty := nonempty_Icc.mpr (by linarith : K/2 ≤ K)
      rcases le_total z w with hzw|hwz
      · rw [max_eq_right hzw]
        exact (h.2.2.2.2 he _ ne Subset.rfl).1
      rw [max_eq_left hwz]
      exact h.1
    exact h.1
  obtain ⟨x,hx,y,hy,hdata,hsize⟩ := sample_of_maximum hs hk hd ha (hz.trans_le ht) cont low
  refine ⟨x,hx,y,hy,(mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ a/3)).trans hsize,?_,?_⟩
  · intro he
    have hwt : w ≤ t := by simp [t,he]
    exact (mul_le_mul_of_nonneg_left hwt (by positivity : 0 ≤ a/3)).trans hsize
  intro G hG
  have eq := unique G hG
  have point : onSet G (Data.band K) δ x y := by
    intro k hmem
    rw [← eq.error hx hy ((half_pos hk).trans_le hmem.1)]
    exact hdata k hmem
  refine ⟨point,?_,?_⟩
  · unfold onMean
    rw [← eq.average hx hy hk]
    exact mean_le hk ((cont x hx y hy).integrableOn_compact isCompact_Icc) hdata
  intro I ne sub
  exact csSup_le (ne.image _) (by rintro _ ⟨k,hk',rfl⟩; exact point k (sub hk'))

def SampleRates (l : ℕ) (β ε D d : ℝ) : Prop :=
  let m := (l:ℝ)+β
  let S := smallClass l β ε
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) →
    CommonSample S energyError K δ D (a*psi2 m K δ (effectiveRadius K δ)) (a*psi2 m K δ K) ∧
    CommonSample S uniformError K δ D (a*psiInf m K δ (effectiveRadius K δ)) (a*psiInf m K δ K)

theorem OptimalRates.samples {H : Radial.Profile} {l : ℕ} {β ε D d : ℝ} {F : Forward}
    (c : ClassicalFacts H) (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1)
    (he : 0 < ε) (f : ForwardProblem (smallClass l β ε) F)
    (unique : ∀ T ⊆ differentiableMedia, ∀ G : Forward, ForwardProblem T G → Agrees T F G)
    (h : OptimalRates l β ε D d) : SampleRates l β ε D d := by
  let S := smallClass l β ε
  obtain ⟨x,hx,_⟩ := smallClass_distinct hm hb hv he
  have hs : S.Nonempty := ⟨x,hx⟩
  have hl : 1 ≤ l := by exact_mod_cast (by linarith : (1:ℝ) ≤ (l:ℝ))
  have reg := regular_inclusion hl (show S ⊆ regular l β ε from small_regular)
  obtain ⟨a,_,ha,_,rates⟩ := h
  refine ⟨a/3,by positivity,?_⟩
  filter_upwards [rates,eventually_ge_atTop (2:ℝ)] with K rate hK
  intro δ hd hδ
  have hk : 0 < K := by linarith
  have hq := hk.trans_le (radius_budget hk hd).1
  have pos : Data.band K ⊆ Ioi (0:ℝ) := fun _ hx => (half_pos hk).trans_le hx.1
  have cont (u : Medium) (hu : u ∈ S) (v : Medium) (hv : v ∈ S) :
      ContinuousOn (mismatch F u v) (Data.band K) :=
    ((forward_continuous c f hu (reg hu)).sub (forward_continuous c f hv (reg hv))).norm.mono pos
  obtain ⟨p,q⟩ := rate δ hd hδ F f
  exact ⟨p.common hs hk hd ha (by unfold psi2; positivity) (by unfold psi2; positivity)
      cont (unique S reg),
    q.common hs hk hd ha (by unfold psiInf; positivity) (by unfold psiInf; positivity)
      cont (unique S reg)⟩

#print axioms OptimalRates.samples
end Helmholtz.Simple.Diff.LowerAudit
end
