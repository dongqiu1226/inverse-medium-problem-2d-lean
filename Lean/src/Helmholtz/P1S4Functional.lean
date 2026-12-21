import Helmholtz.P1S4CFC

/-! Lemma 4.2, C. The two resolvents are factored by the
continuous functional calculus. This gives operator bounds
independent of the time and of the particular medium. -/
noncomputable section
open Set Filter Topology Metric Helmholtz.Data Helmholtz.Interfaces
open scoped Real
namespace Helmholtz.P1S4Calculus

def propagator (J : Op) (χ : ℝ → ℝ) (h t : ℝ) : Op := cfc (time χ h t) J

variable {χ : ℝ → ℝ}

theorem factor_point (hp : tsupport χ ⊆ Ioi 0) (h t : ℝ) {z : ℂ}
    (hz : z = (z.re:ℂ)) :
    time χ h t z = z * time (lifted χ) h t z * z := by
  by_cases he : z.re = 0
  · have hz' : z = 0 := by rw [hz,he,Complex.ofReal_zero]
    have hc : χ (energy z) = 0 := by
      by_contra hn
      have ha : 0 < energy z := hp (subset_tsupport _ hn)
      norm_num [energy,he] at ha
    rw [time,hc,Complex.ofReal_zero,mul_zero,hz',zero_mul,mul_zero]
  have h₁ : (z.re:ℂ) ≠ 0 := by exact_mod_cast he
  have h₂ : z * (1+(energy z:ℂ)) = 1 := by
    rw [energy,Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_one,show (1:ℂ)+((z.re:ℂ)⁻¹-1)=(z.re:ℂ)⁻¹ by ring,
      hz,Complex.ofReal_re,mul_inv_cancel₀ h₁]
  unfold time lifted
  rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_one]
  calc
    _ = (z * (1 + (energy z:ℂ)))^2 *
        (Complex.exp (((-t * energy z / h:ℝ):ℂ)*Complex.I) * (χ (energy z):ℂ)) := by
        rw [h₂,one_pow,one_mul]
    _ = _ := by ring

theorem factor {J : Op} (hj : IsSelfAdjoint J) (hc : Continuous χ)
    (hk : HasCompactSupport χ) (hp : tsupport χ ⊆ Ioi 0) (h t : ℝ) :
    propagator J χ h t = J * propagator J (lifted χ) h t * J := by
  have hcont := continuous_time (lift_cont hc) (lift_compact hk) (lift_pos hp) h t
  have hu : cfc (id : ℂ → ℂ) J = J := cfc_id ℂ J hj.isStarNormal
  unfold propagator
  calc
    _ = cfc (fun z => z * time (lifted χ) h t z * z) J := by
      exact cfc_congr (fun z hz => factor_point hp h t (hj.mem_spectrum_eq_re hz))
    _ = _ := by
      refine (cfc_mul (fun z => z * time (lifted χ) h t z) id J
        (continuous_id.mul hcont).continuousOn continuous_id.continuousOn).trans ?_
      rw [hu]
      exact congrArg (· * J) ((cfc_mul id (time (lifted χ) h t) J
        continuous_id.continuousOn hcont.continuousOn).trans (by rw [hu]))

theorem norm_bound (hc : Continuous χ) (hk : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : Op, ∀ h t : ℝ, ‖propagator J χ h t‖ ≤ C := by
  obtain ⟨C,hC,h₁⟩ := uniform hc hk
  exact ⟨C,hC,fun _ h t => norm_cfc_le hC.le (fun z _ => h₁ h t z)⟩

#print axioms factor_point
#print axioms factor
#print axioms norm_bound
end Helmholtz.P1S4Calculus
end
