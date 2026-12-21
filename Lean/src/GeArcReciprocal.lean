import GeArcOffDecay

/-!
Lemma 5.6, lines 1771–1774. Classification C.
Obtain the differentiability and bounds used by the nonstationary
argument directly from the lower bound on the phase derivative.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def reciprocal (v : Scalar) (t : ℝ) := 1/v t
def recipD (v w : Scalar) (t : ℝ) := -(w t)*(reciprocal v t)^2
def recipDD (v w z : Scalar) (t : ℝ) :=
  -(z t)*(reciprocal v t)^2 - 2*w t*reciprocal v t*recipD v w t

def recipCost (M δ : ℝ) := 1/δ + M*(1/δ)^2 + 2*M*(1/δ)*(M*(1/δ)^2)

variable {a b M δ t : ℝ} {v w z : Scalar}

theorem recip_diff (hv : HasDerivAt v (w t) t) (h : v t ≠ 0) :
    HasDerivAt (reciprocal v) (recipD v w t) t := by
  have ht := (hasDerivAt_const t (1:ℝ)).div hv h
  unfold reciprocal recipD
  refine ht.congr_deriv ?_
  unfold reciprocal
  field_simp
  <;> ring

theorem recip_diff₂ (hv : HasDerivAt v (w t) t) (hw : HasDerivAt w (z t) t)
    (h : v t ≠ 0) : HasDerivAt (recipD v w) (recipDD v w z t) t := by
  have ht := hw.neg.mul ((recip_diff hv h).pow 2)
  unfold recipD recipDD
  refine ht.congr_deriv ?_
  norm_num
  <;> ring

theorem recip_regular (hv : Twice v w z a b) (hd : 0 < δ)
    (hl : ∀ t ∈ Icc a b, δ ≤ |v t|) :
    Twice (reciprocal v) (recipD v w) (recipDD v w z) a b ∧
    ∀ t ∈ Icc a b, v t*reciprocal v t = 1 := by
  have hh (t : ℝ) (ht : t ∈ Icc a b) : v t ≠ 0 := abs_pos.mp (hd.trans_le (hl t ht))
  have h₁ := fun t ht ↦ recip_diff (hv.1.1 t ht) (hh t ht)
  have h₂ := fun t ht ↦ recip_diff₂ (hv.1.1 t ht) (hv.2.1 t ht) (hh t ht)
  have hc : ContinuousOn (reciprocal v) (Icc a b) :=
    fun t ht ↦ (h₁ t ht).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (recipD v w) (Icc a b) :=
    fun t ht ↦ (h₂ t ht).continuousAt.continuousWithinAt
  refine ⟨⟨⟨h₁,hc'⟩,h₂,?_⟩,?_⟩
  · exact (hv.2.2.neg.mul (hc.pow 2)).sub
      (((continuousOn_const.mul hv.1.2).mul hc).mul hc')
  intro t ht
  unfold reciprocal
  have h := hh t ht
  field_simp

theorem recip_bound (hm : 0 ≤ M) (hd : 0 < δ)
    (h : δ ≤ |v t|) (hw : |w t| ≤ M) (hz : |z t| ≤ M) :
    |reciprocal v t| ≤ recipCost M δ ∧ |recipD v w t| ≤ recipCost M δ ∧
    |recipDD v w z t| ≤ recipCost M δ := by
  have hu : |reciprocal v t| ≤ 1/δ := by
    rw [reciprocal,abs_div,abs_one]
    exact one_div_le_one_div_of_le hd h
  have h₁ : |recipD v w t| ≤ M*(1/δ)^2 := by
    rw [recipD,abs_mul,abs_neg,abs_pow]
    exact mul_le_mul hw (pow_le_pow_left₀ (abs_nonneg _) hu 2) (sq_nonneg _) hm
  have h₂ := mul_le_mul hz (pow_le_pow_left₀ (abs_nonneg _) hu 2) (sq_nonneg _) hm
  have h₃ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hw
    (by norm_num : (0:ℝ) ≤ 2)) hu (abs_nonneg _) (by positivity)) h₁
    (abs_nonneg _) (by positivity)
  have hp : 0 ≤ 2*M*(1/δ)*(M*(1/δ)^2) := by positivity
  have hp' : 0 ≤ M*(1/δ)^2 := by positivity
  have hp'' : 0 ≤ 1/δ := by positivity
  unfold recipCost
  refine ⟨by linarith,by linarith,(abs_sub _ _).trans ?_⟩
  simp only [abs_mul,abs_pow,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [h₂,h₃,hp'']

#print axioms recip_diff
#print axioms recip_diff₂
#print axioms recip_regular
#print axioms recip_bound
end Helmholtz.Simple.FiniteMorse.RealArc
end
