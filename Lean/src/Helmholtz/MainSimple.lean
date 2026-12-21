import Helmholtz.SimplePaper
import Helmholtz.Uniqueness

/-!
Lines 254–284. All suprema are over actual pairs of media. The matching
lower examples are assumptions in this file. Their sizes and tolerances
remain visible as independent obligations. The amplitude of an example is
never assumed to attain the supremum. The single-frequency lower bound
uses the exponential floor, whereas the interval lower bound does not.
-/
noncomputable section
open Set Filter MeasureTheory Helmholtz.Data Helmholtz.Simple
open Helmholtz2D.Radius
open scoped Topology

namespace Helmholtz.Moduli

/-- Radius comparison for the single-frequency optimality range. -/
theorem radius_ceiling {K δ D : ℝ} (hk : 2 ≤ K) (hD : 0 < D)
    (hfloor : Real.exp (-(D*K)) ≤ δ) :
    radius K δ ≤ (D + 3) * K := by
  have hK : 0 < K := by linarith
  have hd := (Real.exp_pos _).trans_le hfloor
  have hs : 1 / δ ≤ Real.exp (D*K) := by
    have t := one_div_le_one_div_of_le (Real.exp_pos _) hfloor
    simpa only [Real.exp_neg, one_div, inv_inv] using t
  have hu : Real.exp 1 + 1/δ ≤ Real.exp (D*K+2) := by
    have a : Real.exp 1 ≤ Real.exp (D*K+1) :=
      Real.exp_le_exp.mpr (le_add_of_nonneg_left (mul_nonneg hD.le hK.le))
    have b := hs.trans (Real.exp_le_exp.mpr (show D*K ≤ D*K+1 by linarith))
    have e : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h2 := mul_le_mul_of_nonneg_left e (Real.exp_pos (D*K+1)).le
    rw [show D*K+2 = (D*K+1)+1 by ring, Real.exp_add]
    linarith only [a, b, h2]
  have hl : logBudget δ ≤ D*K+2 :=
    (Real.log_le_iff_le_exp (by positivity : 0 < Real.exp 1 + 1/δ)).mpr hu
  have hL : 0 ≤ logBudget δ := zero_le_one.trans (budget_one hd)
  have hden := denom_one hK hL
  have frac : logBudget δ / denom K (logBudget δ) ≤ logBudget δ :=
    (div_le_iff₀ (zero_lt_one.trans_le hden)).mpr (le_mul_of_one_le_right hL hden)
  unfold radius
  linarith

/-- If Q is comparable with K, a lower witness for Ψ(Q) is also a
witness for Ψ(K). The first two terms are collected as z. -/
theorem compare_cost {m K Q R z : ℝ} (hm : 0 < m) (hk : 0 < K)
    (hR : 1 ≤ R) (hQ : 0 < Q) (hu : Q ≤ R*K) (hz : 0 ≤ z) :
    R ^ (-m) * (z + K ^ (-m)) ≤ z + Q ^ (-m) := by
  rw [mul_add, ← Real.mul_rpow (zero_le_one.trans hR) hk.le]
  exact add_le_add (mul_le_of_le_one_left hz
    (Real.rpow_le_one_of_one_le_of_nonpos hR (neg_nonpos.mpr hm.le)))
    (Real.rpow_le_rpow_of_nonpos hQ hu (neg_nonpos.mpr hm.le))

variable {S : Set Medium} {F : Forward} {m K δ : ℝ} {p : Parameters m}

/-- The mean-data uniqueness claim in line 283 follows from the band theorem. -/
theorem unique (hi : PaperInput S F m p) (hK : 2 ≤ K) {a b : Medium}
    (ha : a ∈ S) (hb : b ∈ S)
    (hd : ∀ᵐ k ∂volume.restrict (Data.band K), F a k = F b k) : a.n = b.n := by
  have hm : 0 < m := by linarith [p.hm]
  exact Helmholtz.Uniqueness.from_mean (C := p.bandCost)
    (by linarith : 0 < K) hm (by positivity : 0 < m / (m + 1/2))
    (by positivity : 0 < m + 1/2)
    (fun _ hδ he => (paper_band hi hK hδ ha hb he).1) hd

def exampleAt (S : Set Medium) (F : Forward) (J : Medium → Medium → ℝ) (K δ l : ℝ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, onSet F (Data.band K) δ a b ∧ l ≤ J a b

/-- Lines 267–281. Concurrent estimates for a fixed tolerance.
The lower constant is uniform in K and the chosen frequency. -/
def Optimal (S : Set Medium) (F : Forward) (J : Medium → Medium → ℝ)
    (K δ D m c U V Z : ℝ) : Prop :=
  let q := Z + radius K δ ^ (-m)
  let k := Z + K ^ (-m)
  (c*q ≤ omega S F J (Data.band K) δ ∧ omega S F J (Data.band K) δ ≤ U*q) ∧
  (c*q ≤ modulus S J (onMean F K δ) ∧ modulus S J (onMean F K δ) ≤ U*q) ∧
  (Real.exp (-(D*K)) ≤ δ → ∀ t ∈ Data.band K,
    c * (D+3) ^ (-m) * k ≤ omega S F J {t} δ ∧ omega S F J {t} δ ≤ V*k)

theorem optimal_of_sample {J : Medium → Medium → ℝ} {c U V Z D : ℝ}
    (hm : 0 < m) (hk : 2 ≤ K) (hδ : 0 < δ) (hD : 0 < D)
    (hc : 0 < c) (hz : 0 ≤ Z)
    (hint : ∀ a ∈ S, ∀ b ∈ S, IntegrableOn (mismatch F a b) (Data.band K))
    (hband : ∀ a ∈ S, ∀ b ∈ S, onMean F K δ a b →
      J a b ≤ U * (Z + radius K δ ^ (-m)))
    (hsingle : ∀ a ∈ S, ∀ b ∈ S, ∀ t ∈ Data.band K, mismatch F a b t ≤ δ →
      J a b ≤ V * (Z + K ^ (-m)))
    (hlow : exampleAt S F J K δ (c * (Z + radius K δ ^ (-m)))) :
    Optimal S F J K δ D m c U V Z := by
  have hK : 0 < K := by linarith
  obtain ⟨hb, hmean, hsingle'⟩ := three_moduli hK hint hband hsingle hlow
  refine ⟨hb, hmean, ?_⟩
  intro hfloor t ht
  have hcmp := compare_cost hm hK (by linarith : 1 ≤ D+3)
    (hK.trans_le (radius_ge hK hδ)) (radius_ceiling hk hD hfloor) hz
  refine ⟨?_, (hsingle' t ht).2⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hcmp hc.le).trans (hsingle' t ht).1

theorem sharp_two_norms {c D : ℝ}
    (hi : PaperInput S F m p) (hk : 2 ≤ K) (hδ : 0 < δ) (hD : 0 < D) (hc : 0 < c)
    (lo₂ : exampleAt S F energyError K δ (c * psi2 m K δ (radius K δ)))
    (loMax : exampleAt S F uniformError K δ (c * psiInf m K δ (radius K δ))) :
    Optimal S F energyError K δ D m c p.bandCost p.A
      ((δ/K) ^ (m/(m+1/2)) + δ ^ (m+1/2)) ∧
    Optimal S F uniformError K δ D m c p.bandCost p.A
      ((δ/K) ^ (m/(m+3/2)) + δ ^ m) := by
  have hp : 0 < K := by linarith
  have hm : 0 < m := by linarith [p.hm]
  have hint : ∀ a ∈ S, ∀ b ∈ S, IntegrableOn (mismatch F a b) (Data.band K) :=
    fun a ha b hb => (hi.continuous a ha b hb K hk).integrableOn_compact isCompact_Icc
  constructor
  · exact optimal_of_sample hm hk hδ hD hc (by positivity) hint
      (fun _ ha _ hb he => (paper_band hi hk hδ ha hb he).1)
      (fun _ ha _ hb _ ht he => (paper_single hi hk ha hb ht he).1) lo₂
  · exact optimal_of_sample hm hk hδ hD hc (by positivity) hint
      (fun _ ha _ hb he => (paper_band hi hk hδ ha hb he).2)
      (fun _ ha _ hb _ ht he => (paper_single hi hk ha hb ht he).2) loMax

/-- Uniform sharp and sharpband, with samples required only on
0 < δ ≤ K^(-d). The exponential floor is internal to Optimal. -/
theorem sharp {c D d : ℝ} (hi : PaperInput S F m p)
    (hD : 0 < D) (hd : 0 < d) (hc : 0 < c)
    (samples : ∀ᶠ R : ℝ in atTop, ∀ t : ℝ, 0 < t → t ≤ R ^ (-d) →
      LowerSamples S F energyError m (m/(m+1/2)) (m+1/2) R t c ∧
      LowerSamples S F uniformError m (m/(m+3/2)) m R t c) :
    ∀ᶠ R : ℝ in atTop, ∀ t : ℝ, 0 < t → t ≤ R ^ (-d) →
      Optimal S F energyError R t D m (c/3) p.bandCost p.A
        ((t/R) ^ (m/(m+1/2)) + t ^ (m+1/2)) ∧
      Optimal S F uniformError R t D m (c/3) p.bandCost p.A
        ((t/R) ^ (m/(m+3/2)) + t ^ m) := by
  filter_upwards [samples, eventually_ge_atTop (2 : ℝ)] with R hR hk
  intro t ht hu
  obtain ⟨l, u⟩ := hR t ht hu
  exact sharp_two_norms hi hk ht hD (by positivity : 0 < c/3)
    (lower_witness hc l) (lower_witness hc u)

#print axioms sharp
#print axioms radius_ceiling
#print axioms compare_cost
#print axioms unique
#print axioms optimal_of_sample
#print axioms sharp_two_norms

end Helmholtz.Moduli
end
