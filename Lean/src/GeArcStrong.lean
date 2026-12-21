import GeArcWeighted

/-!
Lemma 5.6, lines 1787–1791 and 1831. Classification C.
Use the same chart at x and at zero. The phase has at most five
derivatives, its fifth derivative carrying the factor ρ.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def mainJetCost (α β M U : ℝ) :=
  amplitudeCost α M * (1+(U+1)*Stretch α β)

variable {R α β b M U ρ x : ℝ} {A F : Trace}

theorem Morse.weighted_pair (p : Morse R α β) (hR : 0 < R) (ha : 0 < α)
    (hρ : 0 < ρ) (hU : ρ ≤ U) (hx : x ∈ win R α)
    (hf : Whole R F) (hp : (fun t ↦ (F t).v) = p.h) (hA : Whole R A)
    (h₁ : Weighted R M ρ F) (h₂ : Weighted R M ρ A) :
    Match True (Sample.uniform (amplitudeCost α M))
      ((U+1)*Stretch α β*|x|/ρ)
      (pull A (speed F) p.inv x) (pull A (speed F) p.inv 0) := by
  let d := (U+1)*Stretch α β*|x|/ρ
  have hh := p.inverse_width hR ha hx
  have hu := hρ.trans_le hU
  have hs := p.beta_pos ha hx
  have hK : 0 ≤ Stretch α β := by unfold Stretch; positivity
  have hz : (0:ℝ) ∈ win R α := abs_lt.mp (by rw [abs_zero]; positivity)
  have hw : |p.inv x| ≤ d := by
    apply hh.trans
    apply (le_div_iff₀ hρ).mpr
    exact (mul_le_mul_of_nonneg_left (show ρ ≤ U+1 by linarith)
      (mul_nonneg hK (abs_nonneg _))).trans_eq (by ring)
  have ht : |p.inv x|/ρ ≤ d := by
    apply div_le_div_of_nonneg_right _ hρ.le
    exact hh.trans ((le_mul_of_one_le_left (mul_nonneg hK (abs_nonneg _))
      (show 1 ≤ U+1 by linarith)).trans_eq (by ring))
  refine matched_pull p p ha (by positivity) hx hz hf hf hp hp ?_ ?_
  · intro t ht'
    have he : |t*p.inv x - t*p.inv 0| ≤ |p.inv x| := by
      rw [p.origin hR ha,mul_zero,sub_zero,abs_mul,abs_of_nonneg ht'.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht'.2
    exact h₁.match_samples hf hρ (inside (p.at_inv ha hx).1 ht')
      (inside (p.at_inv ha hz).1 ht') (he.trans hw)
      ((div_le_div_of_nonneg_right he hρ.le).trans ht)
  · exact h₂.match_samples hA hρ (p.at_inv ha hx).1 (p.at_inv ha hz).1
      (by rwa [p.origin hR ha,sub_zero]) (by rwa [p.origin hR ha,sub_zero])

theorem Morse.strong (p : Morse R α β) (hR : 0 < R) (ha : 0 < α) (hb : 0 < b)
    (hB : b < R*Real.sqrt α) (hρ : 0 < ρ) (hU : ρ ≤ U)
    (hf : Whole R F) (hp : (fun t ↦ (F t).v) = p.h) (hA : Whole R A)
    (he : Vanish A (p.inv (-b))) (he' : Vanish A (p.inv b))
    (h₁ : Weighted R M ρ F) (h₂ : Weighted R M ρ A) :
    Strong (p.amplitude ha hB hf hp hA he he') (mainJetCost α β M U) ρ := by
  have hz : (0:ℝ) ∈ sym b := ⟨neg_nonpos.mpr hb.le,hb.le⟩
  have hm (x : ℝ) (hx : x ∈ sym b) :=
    p.weighted_pair hR ha hρ hU (window_inside hB hx) hf hp hA h₁ h₂
  have hh := hm 0 hz
  have ht : 0 ≤ amplitudeCost α M := hh.1.nonneg
  have hs := p.beta_pos ha (window_inside hB hz)
  have hu := hρ.trans_le hU
  have hl : amplitudeCost α M ≤ mainJetCost α β M U := by
    unfold mainJetCost Stretch
    exact le_mul_of_one_le_right ht (le_add_of_nonneg_right (by positivity))
  refine ⟨⟨hh.1.1.trans hl,hh.2.1.1.trans hl,(hh.2.2 trivial).1.trans hl⟩,?_⟩
  intro x hx
  have hw := (hm x hx).2.2 trivial
  refine ⟨hw.1.trans hl,(mul_le_mul_of_nonneg_left hw.2.2 hρ.le).trans ?_⟩
  change ρ * (amplitudeCost α M * ((U+1)*Stretch α β*|x|/ρ)) ≤ _
  unfold mainJetCost
  rw [show ρ * (amplitudeCost α M * ((U+1)*Stretch α β*|x|/ρ)) =
    amplitudeCost α M * ((U+1)*Stretch α β*|x|) by field_simp]
  nlinarith only [mul_nonneg ht (abs_nonneg x)]

#print axioms Morse.weighted_pair
#print axioms Morse.strong
end Helmholtz.Simple.FiniteMorse.RealArc
end
