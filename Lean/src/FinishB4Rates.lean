import FinishB4Small
import HourSharp

/-! main.tex 277–285. Work directly with the output of Theorem 1.2.
None of the assertions at zero tolerance substitutes zero in logBudget.
For a power tolerance choose the exponential floor with D = d. -/
noncomputable section
namespace Helmholtz.Simple.Diff
open Helmholtz.Data
open Helmholtz.P1S5Prior (medium_eq)
open Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 2100000

variable {S : Set Medium} {F : Forward} {a b : Medium} {m K δ d : ℝ}

theorem UpperRates.unique_mean (h : UpperRates S F m) (hm : 5 ≤ m) (hK : 2 ≤ K)
    (ha : a ∈ S) (hb : b ∈ S) (hz : onMean F K 0 a b) : a = b := by
  obtain ⟨C,_,hu⟩ := h
  have hk : 0 < K := by linarith
  have hs : 0 < m := by linarith
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun δ : ℝ => δ/K) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div] using hid.div_const K
  have ht := (hdiv.rpow_const_nhds_zero (by positivity : 0 < m/(m+1/2))).add
    (hid.rpow_const_nhds_zero (by positivity : 0 < m+1/2))
  rw [add_zero] at ht
  apply medium_eq
  apply Helmholtz.Uniqueness.vanishing_estimate (C:=C) hk hs ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hp : 0 < t := ht'
  exact ((hu K hK a ha b hb).2 t hp
    ((show Data.mean (mismatch F a b) K ≤ 0 from hz).trans hp.le)).1

theorem UpperRates.unique_ae (h : UpperRates S F m) (hm : 5 ≤ m) (hK : 2 ≤ K)
    (ha : a ∈ S) (hb : b ∈ S)
    (hz : ∀ᵐ k ∂volume.restrict (Data.band K), F a k = F b k) : a = b := by
  apply h.unique_mean hm hK ha hb
  have ht : (∫ k in Data.band K, mismatch F a b k) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with k hk
    simp [mismatch,hk]
  simp [onMean,Data.mean,ht]

def Bracket (c C ψ Ω : ℝ) : Prop := c*ψ ≤ Ω ∧ Ω ≤ C*ψ

def PowerBand (S : Set Medium) (F : Forward) (J : Medium → Medium → ℝ)
    (K δ k c C ψ : ℝ) : Prop :=
  c*ψ ≤ omega S F J (Data.band K) δ ∧
  omega S F J (Data.band K) δ ≤ omega S F J {k} δ ∧
  omega S F J {k} δ ≤ C*ψ

theorem power_floor (hk : 0 < K) (hd : 0 < d) :
    Real.exp (-(d*K)) ≤ K^(-d) := by
  rw [Real.rpow_def_of_pos hk,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hk) hd.le,hd]

theorem SharpRates.power (h : SharpRates S F m) (hd : 0 < d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ K : ℝ in atTop, ∀ k ∈ Data.band K,
      let δ := K^(-d)
      PowerBand S F energyError K δ k c C (psi2 m K δ K) ∧
      PowerBand S F uniformError K δ k c C (psiInf m K δ K) := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨c,hc,ht⟩ := hq d d hd hd
  refine ⟨c/3 * (d+3)^(-m),q.A,by positivity,q.hA,?_⟩
  filter_upwards [ht,eventually_gt_atTop (0:ℝ)] with K hK hk
  intro k hk'
  obtain ⟨u,v⟩ := hK (K^(-d)) (Real.rpow_pos_of_pos hk _) le_rfl
  exact ⟨u.2 (power_floor hk hd) k hk',v.2 (power_floor hk hd) k hk'⟩

def MeanBand (S : Set Medium) (F : Forward) (J : Medium → Medium → ℝ)
    (K δ c C ψ : ℝ) : Prop :=
  Bracket c C ψ (omega S F J (Data.band K) δ) ∧
  Bracket c C ψ (modulus S J (onMean F K δ))

theorem SharpRates.mean (h : SharpRates S F m) (hd : 0 < d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) →
      MeanBand S F energyError K δ c C (psi2 m K δ (effectiveRadius K δ)) ∧
      MeanBand S F uniformError K δ c C (psiInf m K δ (effectiveRadius K δ)) := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨c,hc,ht⟩ := hq 1 d zero_lt_one hd
  refine ⟨c/3,q.bandCost,by positivity,q.bandCost_positive,?_⟩
  filter_upwards [ht] with K hK
  intro δ hδ hu
  obtain ⟨u,v⟩ := hK δ hδ hu
  exact ⟨⟨u.1.1,u.1.2.1⟩,⟨v.1.1,v.1.2.1⟩⟩

#print axioms UpperRates.unique_mean
#print axioms UpperRates.unique_ae
#print axioms SharpRates.power
#print axioms SharpRates.mean
end Helmholtz.Simple.Diff
end
