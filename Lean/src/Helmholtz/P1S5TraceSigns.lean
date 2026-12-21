import Helmholtz.P1S5Signs

/-!
Class C. Lemma 5.9, source/main.tex 3131–3157.
A one-sided trace has one-sided angular derivatives through every
order with one continuous derivative left.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open MeasureTheory AddCircle Real
open scoped Classical
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1250000

def Spectrum (σ : Bool) (f : ℝ → ℂ) :=
  ∀ l : ℤ, l ∉ Set.range (mode σ) → coeff f l = 0

variable {σ : Bool} {f g : ℝ → ℂ}

theorem Spectrum.derivative (hf : Spectrum σ f) (hp : Function.Periodic f (2*π))
    (hg : Continuous g) (hd : ∀ t, HasDerivAt f (g t) t) :
    Spectrum σ g := by
  intro l hl
  have hper : f (2*π) = f 0 := by simpa using hp 0
  by_cases he : l = 0
  · subst l
    rw [coeff,fourierCoeffOn_eq_integral]
    simp only [neg_zero,fourier_zero,one_smul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hg.intervalIntegrable _ _),hper,sub_self,smul_zero]
  rcases lt_or_gt_of_ne he with hn|hn
  · obtain ⟨n,rfl⟩ := (range_neg l).mpr hn
    apply norm_eq_zero.mp
    rw [coeff_deriv hper hd hg,hf _ hl,norm_zero,mul_zero]
  obtain ⟨n,rfl⟩ := (range_pos l).mpr hn
  apply norm_eq_zero.mp
  rw [coeff_deriv hper hd hg,hf _ hl,norm_zero,mul_zero]

theorem Spectrum.signed (hf : Spectrum σ f) (hp : Function.Periodic f (2*π))
    (hp' : Function.Periodic g (2*π)) (hg : Continuous g)
    (hd : ∀ t, HasDerivAt f (g t) t) : Signed σ f := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  obtain ⟨u,rfl⟩ := descend hp hc
  obtain ⟨v,rfl⟩ := descend hp' hg
  have hu : Graph u v := hd
  have he : project σ u = u := by
    apply wave_ext
    intro l
    unfold project
    rw [proj_coeff (hu.sum σ)]
    split
    · rfl
    rename_i hl
    have hh := hf l hl
    rw [show coeff (asReal u) = fourierCoeff u from unroll _] at hh
    exact hh.symm
  exact ⟨u,he ▸ band_project u σ,rfl⟩

#print axioms Spectrum.derivative
#print axioms Spectrum.signed
end Helmholtz.P1S5Angular
end
