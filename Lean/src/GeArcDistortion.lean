import GeArcPulled

/-!
Lemma 5.6, lines 1826–1829. Classification C.
Compare the two charts first at the same original coordinate.
Then use the quantitative lower secant bound of the first chart.
Neither closeness nor a derivative bound on the inverse is assumed.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {R α β b M ρ x : ℝ}

def Stretch (α β : ℝ) := Real.sqrt β / α
def shiftCost (R α β M : ℝ) := Stretch α β * (R*sqrtCost M α)

theorem Morse.lower_secant (p : Morse R α β) (ha : 0 < α)
    {t u : ℝ} (ht : t ∈ zone R) (hu : u ∈ zone R) :
    |u-t| ≤ Stretch α β * |chart p.h u - chart p.h t| := by
  have hh := p.pinched t ht
  have hb := ha.trans_le (hh.1.trans hh.2)
  have hv := Real.sqrt_pos.mpr hb
  have he : Stretch α β * (α/Real.sqrt β) = 1 := by
    unfold Stretch
    field_simp
  have hz := mul_le_mul_of_nonneg_left (p.secant ha ht hu)
    (show 0 ≤ Stretch α β by unfold Stretch; positivity)
  rwa [← mul_assoc,he,one_mul] at hz

theorem Morse.inverse_width (p : Morse R α β) (hR : 0 < R)
    (ha : 0 < α) (hx : x ∈ win R α) : |p.inv x| ≤ Stretch α β * |x| := by
  have h := p.at_inv ha hx
  simpa only [h.2,show chart p.h 0 = 0 by simp [chart],sub_zero] using
    p.lower_secant ha (t := 0) ⟨neg_lt_zero.mpr hR,hR⟩ h.1

theorem Morse.inverse_shift (p q : Morse R α β) (ha : 0 < α) (hr : 0 ≤ ρ)
    (h : ∀ t ∈ zone R, Coupled M ρ (p.h t) (q.h t)) (hx : x ∈ win R α) :
    |p.inv x - q.inv x| ≤ shiftCost R α β M*ρ := by
  have ht := p.at_inv ha hx
  have hu := q.at_inv ha hx
  have hh := avg_pair norm_triangular (norm_dominated norm_triangular)
    p.continuous q.continuous hu.1 hu.1 (fun v hv ↦ h _ (inside hu.1 hv))
  have hv := hh.sqrt ha (avg_range norm_triangular p.continuous p.pinched hu.1).1
    (avg_range norm_triangular q.continuous q.pinched hu.1).1 hr
  have hw : |chart p.h (q.inv x) - chart q.h (q.inv x)| ≤ R*(sqrtCost M α*ρ) := by
    unfold chart Q
    rw [← mul_sub,abs_mul]
    exact mul_le_mul (abs_lt.mpr hu.1).le hv.2.2 (abs_nonneg _)
      ((abs_nonneg _).trans (abs_lt.mpr hu.1).le)
  have hs := p.lower_secant ha ht.1 hu.1
  rw [ht.2] at hs
  rw [hu.2] at hw
  have hb := p.beta_pos ha hx
  rw [abs_sub_comm]
  exact hs.trans ((mul_le_mul_of_nonneg_left hw
    (show 0 ≤ Stretch α β by unfold Stretch; positivity)).trans_eq
      (by unfold shiftCost; ring))

#print axioms Morse.lower_secant
#print axioms Morse.inverse_width
#print axioms Morse.inverse_shift
end Helmholtz.Simple.FiniteMorse.RealArc
end
