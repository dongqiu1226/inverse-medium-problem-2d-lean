import FinishB4Rates
import P1S5FlightArea

/-! The paper's measurement is the arithmetic mean of e. As a further
corollary, the same rate holds for the root-mean-square measurement, or
for a mean-square tolerance δ². Keep square integrability in both tests. -/
noncomputable section
namespace Helmholtz.Simple.Diff
open Helmholtz.Data
open Set Filter MeasureTheory
open scoped Topology ENNReal
set_option maxHeartbeats 2400000

variable {S : Set Medium} {F : Forward} {J : Medium → Medium → ℝ} {a b : Medium}
  {m K δ d c C ψ : ℝ}

def onMSE (F : Forward) (K τ : ℝ) (a b : Medium) : Prop :=
  MemLp (mismatch F a b) 2 (volume.restrict (Data.band K)) ∧
    Data.mean (fun t => mismatch F a b t ^ 2) K ≤ τ

def onRMS (F : Forward) (K δ : ℝ) (a b : Medium) : Prop :=
  MemLp (mismatch F a b) 2 (volume.restrict (Data.band K)) ∧
    Real.sqrt (Data.mean (fun t => mismatch F a b t ^ 2) K) ≤ δ

theorem rms_eq_mse (F : Forward) (K : ℝ) (hd : 0 ≤ δ) :
    onRMS F K δ = onMSE F K (δ^2) := by
  funext u v
  exact propext (and_congr_right fun _ =>
    ⟨fun h => (Real.sqrt_le_iff.mp h).2,fun h => Real.sqrt_le_iff.mpr ⟨hd,h⟩⟩)

theorem mean_square_band {f : ℝ → ℝ} (hk : 0 < K)
    (hf : MemLp f 2 (volume.restrict (Data.band K))) :
    (Data.mean f K)^2 ≤ Data.mean (fun t => f t ^ 2) K := by
  letI : IsFiniteMeasure (volume.restrict (Data.band K)) :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc (a:=K/2) (b:=K)).measure_lt_top.ne
  have hu := Helmholtz.Interfaces.RayForms.mean_square hf
  have hmass : (volume.restrict (Data.band K)).real univ = K - K/2 := by
    rw [measureReal_def,Measure.restrict_apply_univ,Data.band,Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
  rw [hmass] at hu
  unfold Data.mean
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg (2/K))).trans_eq ?_
  rw [← mul_assoc,show (2/K)^2*(K-K/2) = 2/K by field_simp <;> ring]

theorem rms_mean (hk : 0 < K) (h : onRMS F K δ a b) : onMean F K δ a b :=
  (Real.le_sqrt_of_sq_le (mean_square_band hk h.1)).trans h.2

theorem set_rms (hK : 2 ≤ K) (hδ : 0 ≤ δ) (ha : ContinuousOn (F a) (Ici 1))
    (hb : ContinuousOn (F b) (Ici 1)) (h : onSet F (Data.band K) δ a b) :
    onRMS F K δ a b := by
  have hc : ContinuousOn (mismatch F a b) (Data.band K) :=
    (ha.sub hb).norm.mono (fun k hk => show 1 ≤ k by linarith [show K/2 ≤ k from hk.1])
  have hi : IntegrableOn (fun k => mismatch F a b k ^ 2) (Data.band K) :=
    (hc.pow 2).integrableOn_compact isCompact_Icc
  rw [rms_eq_mse F K hδ]
  refine ⟨(memLp_two_iff_integrable_sq
    (hc.integrableOn_compact isCompact_Icc).aestronglyMeasurable).mpr hi,?_⟩
  exact Data.mean_le (by linarith) hi
    (fun k hk => pow_le_pow_left₀ (mismatch_nonneg F a b k) (h k hk) 2)

theorem UpperRates.unique_rms (h : UpperRates S F m) (hm : 5 ≤ m) (hK : 2 ≤ K)
    (ha : a ∈ S) (hb : b ∈ S) (hz : onRMS F K 0 a b) : a = b :=
  h.unique_mean hm hK ha hb (rms_mean (by linarith) hz)

def SquareBand (S : Set Medium) (F : Forward) (J : Medium → Medium → ℝ)
    (K δ c C ψ : ℝ) : Prop :=
  Bracket c C ψ (modulus S J (onRMS F K δ)) ∧
  Bracket c C ψ (modulus S J (onMSE F K (δ^2)))

theorem MeanBand.square (h : MeanBand S F J K δ c C ψ) (hK : 2 ≤ K) (hδ : 0 ≤ δ)
    (hs : S.Nonempty) (hc : ∀ a ∈ S, ContinuousOn (F a) (Ici 1))
    {U : ℝ} (hu : ∀ a ∈ S, ∀ b ∈ S, onMean F K δ a b → J a b ≤ U) :
    SquareBand S F J K δ c C ψ := by
  have hsub : errors S J (onSet F (Data.band K) δ) ⊆ errors S J (onRMS F K δ) := by
    rintro x ⟨u,h₁,v,h₂,ht,he⟩
    exact ⟨u,h₁,v,h₂,set_rms hK hδ (hc _ h₁) (hc _ h₂) ht,he⟩
  have ht : errors S J (onRMS F K δ) ⊆ errors S J (onMean F K δ) := by
    rintro x ⟨u,h₁,v,h₂,h₃,he⟩
    exact ⟨u,h₁,v,h₂,rms_mean (by linarith) h₃,he⟩
  have hb : BddAbove (errors S J (onMean F K δ)) := by
    refine ⟨U,?_⟩
    rintro _ ⟨u,h₁,v,h₂,h₃,rfl⟩
    exact hu u h₁ v h₂ h₃
  obtain ⟨u,h₁⟩ := hs
  have hn : (errors S J (onSet F (Data.band K) δ)).Nonempty :=
    ⟨J u u,u,h₁,u,h₁,Helmholtz.P1S5Flow.onSet_self F _ hδ u,rfl⟩
  have hr : Bracket c C ψ (modulus S J (onRMS F K δ)) :=
    ⟨h.1.1.trans (csSup_le_csSup (hb.mono ht) hn hsub),
      (csSup_le_csSup hb (hn.mono hsub) ht).trans h.2.2⟩
  exact ⟨hr,by rw [← rms_eq_mse F K hδ]; exact hr⟩

theorem SharpRates.square (h : SharpRates S F m) (hu : UpperRates S F m) (hs : S.Nonempty)
    (hc : ∀ a ∈ S, ContinuousOn (F a) (Ici 1)) (hd : 0 < d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) →
      SquareBand S F energyError K δ c C (psi2 m K δ (effectiveRadius K δ)) ∧
      SquareBand S F uniformError K δ c C (psiInf m K δ (effectiveRadius K δ)) := by
  obtain ⟨c,C,hc',hC,hm⟩ := h.mean hd
  obtain ⟨A,_,ha⟩ := hu
  refine ⟨c,C,hc',hC,?_⟩
  filter_upwards [hm,eventually_ge_atTop (2:ℝ)] with K h₁ hK
  intro δ hδ hδ'
  obtain ⟨h₂,h₃⟩ := h₁ δ hδ hδ'
  exact ⟨h₂.square hK hδ.le hs hc (fun u h₄ v h₅ h₆ =>
    ((ha K hK u h₄ v h₅).2 δ hδ h₆).1),
    h₃.square hK hδ.le hs hc (fun u h₄ v h₅ h₆ =>
    ((ha K hK u h₄ v h₅).2 δ hδ h₆).2)⟩

#print axioms mean_square_band
#print axioms UpperRates.unique_rms
#print axioms SharpRates.square
end Helmholtz.Simple.Diff
end
