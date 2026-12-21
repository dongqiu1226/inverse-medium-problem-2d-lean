import Helmholtz.P1S4Coefficient

/-! Lemma 4.7, C. The two divided low-pass fields satisfy the
physical and spectral estimates of P1S4Mass. No derivative bound
or Fourier decay assumption is made on the divided multipliers. -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.Nontrapping Helmholtz.Interfaces
open Helmholtz.P1S4Mass Helmholtz.P1Pair Helmholtz.P1Low
open scoped ContDiff SchwartzMap FourierTransform
namespace Helmholtz.P1S4Budget

def divided (m n : ℝ → Plane → ℝ) (θ : Plane → ℂ) (β : 𝓢(Plane,ℂ)) (ε h : ℝ)
    (v : Signal) (x : Plane) : ℂ :=
  factor m n θ h x * 𝓕⁻ (low β h ε v) x

theorem mass {m n : ℝ → Plane → ℝ} (hm : Smoothing m) (hn : Smoothing n)
    (θ β : 𝓢(Plane,ℂ)) (hk : HasCompactSupport (θ : Plane → ℂ))
    (hs : ∀ y, 2 < ‖y‖ → β y = 0) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ)
    (j : ℕ) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v : Signal,
      Mass (divided m n θ β ε h v) ((2*ε+δ)/h) (A*h⁻¹) (D*h^j) ‖v‖ := by
  let K := tsupport (θ : Plane → ℂ)
  let N := 40*(j+4)
  obtain ⟨C,hC,h₁⟩ := factor_derivatives hm hn θ N
  let B := budget β ε
  have hB : 0 ≤ B := by unfold B budget; positivity
  let A := volume.real K * C * B
  let D := P1S4Mass.constant j (volume.real K) C B δ
  refine ⟨A,max 0 D,by unfold A; positivity,le_max_left _ _,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)),h₁] with h hh h₀ h₂ v
  have hp : 0 < h := hh
  have hs₁ := support m n θ h
  have hk₁ : HasCompactSupport (factor m n θ h) :=
    hk.isCompact.of_isClosed_subset (isClosed_tsupport _) hs₁
  let a : 𝓢(Plane,ℂ) := hk₁.toSchwartzMap h₂.1
  have hder (i) (hi : i ≤ N) (x) (_ : x ∈ K) :
      ‖iteratedFDeriv ℝ i a x‖ ≤ C*h^(-(39/40:ℝ)*(40*((j:ℝ)+4))) := by
    apply (h₂.2 i hi x).trans
    have hi' : (i:ℝ) ≤ 40*((j:ℝ)+4) := by exact_mod_cast hi
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hp (show h < 1 from h₀).le (by linarith)) hC.le
  have hx (x) (_ : x ∈ K) : ‖iteratedFDeriv ℝ 0 a x‖ ≤ C := by
    change ‖iteratedFDeriv ℝ 0 (factor m n θ h) x‖ ≤ C
    simpa only [Nat.cast_zero,mul_zero,Real.rpow_zero,mul_one] using h₂.2 0 (Nat.zero_le _) x
  have hb := P1Fourier.compact_budget hk.isCompact a hs₁ 0 hx
  simp only [norm_iteratedFDeriv_zero] at hb
  exact (multiplier hd hp he j hC.le hk.isCompact a β hs₁ hs v hder).weaken
    (norm_nonneg _) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hB)
      (inv_nonneg.mpr hp.le)) (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

#print axioms mass
end Helmholtz.P1S4Budget
end
