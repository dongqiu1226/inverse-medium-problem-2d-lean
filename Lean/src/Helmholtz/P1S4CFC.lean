import Helmholtz.Interfaces

/-! Lemma 4.2, lines 895–898, C. Continuous functional
calculus for the bounded resolvent J = (1+P)^(-1). Compact
positive energy cutoffs vanish near the singular spectral
point of the inverse map. -/
noncomputable section
open Set Filter Topology Metric Helmholtz.Data Helmholtz.Interfaces
open scoped Real
namespace Helmholtz.P1S4Calculus

def energy (z : ℂ) := z.re⁻¹ - 1
def time (χ : ℝ → ℝ) (h t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((-t * energy z / h:ℝ):ℂ)*Complex.I) * (χ (energy z):ℂ)
def lifted (χ : ℝ → ℝ) (E : ℝ) := (1+E)^2 * χ E

variable {χ : ℝ → ℝ}

theorem lift_compact (hk : HasCompactSupport χ) : HasCompactSupport (lifted χ) :=
  hk.mul_left

theorem lift_pos (hp : tsupport χ ⊆ Ioi 0) : tsupport (lifted χ) ⊆ Ioi 0 :=
  (tsupport_mul_subset_right (f:=fun E : ℝ => (1+E)^2) (g:=χ)).trans hp

theorem lift_cont (hc : Continuous χ) : Continuous (lifted χ) := by
  unfold lifted
  fun_prop

theorem vanishes (hk : HasCompactSupport χ) (hp : tsupport χ ⊆ Ioi 0)
    {z : ℂ} (hz : z.re = 0) : ∀ᶠ w in 𝓝 z, χ (energy w) = 0 := by
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn continuous_id.continuousOn
  have hn : ∀ᶠ w in 𝓝 z, w.re < (|R|+2)⁻¹ :=
    (Complex.continuous_re.continuousAt (x:=z)).eventually
      (Iio_mem_nhds (by rw [hz]; positivity))
  filter_upwards [hn] with w hw
  by_contra hx
  have hm := subset_tsupport χ hx
  have he : 0 < energy w := hp hm
  have h₁ : (w.re)⁻¹ ≤ |R|+1 := by
    have h₂ : |energy w| ≤ R := hR _ hm
    unfold energy at h₂
    linarith only [le_abs_self R,(le_abs_self _).trans h₂]
  have h₂ : 0 < w.re := inv_pos.mp (by unfold energy at he; linarith)
  have h₃ := (inv_lt_inv₀ (show 0 < (|R|+2)⁻¹ by positivity) h₂).mpr hw
  rw [inv_inv] at h₃
  linarith

theorem continuous_time (hc : Continuous χ) (hk : HasCompactSupport χ)
    (hp : tsupport χ ⊆ Ioi 0) (h t : ℝ) : Continuous (time χ h t) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z.re = 0
  · apply (continuousAt_const (y:=(0:ℂ))).congr
    filter_upwards [vanishes hk hp hz] with w hw
    simp [time,hw]
  have he : ContinuousAt energy z := (Complex.continuous_re.continuousAt.inv₀ hz).sub
    continuousAt_const
  unfold time
  exact (((continuousAt_const.mul he).div_const h).ofReal.mul continuousAt_const).cexp.mul
    (hc.continuousAt.comp he).ofReal

theorem uniform (hc : Continuous χ) (hk : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h t : ℝ, ∀ z, ‖time χ h t z‖ ≤ C := by
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|R|+1,by positivity,?_⟩
  intro h t z
  rw [time,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real]
  by_cases he : χ (energy z) = 0
  · rw [he,norm_zero]
    positivity
  exact (hR _ (subset_tsupport χ he)).trans ((le_abs_self R).trans
    (le_add_of_nonneg_right zero_le_one))

#print axioms lift_compact
#print axioms lift_pos
#print axioms lift_cont
#print axioms vanishes
#print axioms continuous_time
#print axioms uniform
end Helmholtz.P1S4Calculus
end
