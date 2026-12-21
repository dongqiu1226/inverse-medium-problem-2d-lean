import Helmholtz.P1S4Ratio

/-! Lemma 4.7, C. Uniform physical and spectral budgets for both
low factors, with a free polynomial loss of order at least one. -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.Nontrapping Helmholtz.Interfaces
open Helmholtz.P1S4Mass Helmholtz.P1Pair Helmholtz.P1Low
open scoped ContDiff SchwartzMap FourierTransform
namespace Helmholtz.P1S4Budget

def first (m : ℝ → Plane → ℝ) (θ : Plane → ℂ) (β : 𝓢(Plane,ℂ)) (ε h : ℝ)
    (q : Signal) (x : Plane) : ℂ :=
  θ x / (m h x:ℂ) * 𝓕⁻ (low β h ε q) x

theorem increase {q : P1S4Integral.Field} {S A D Q A' D' h : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hh : 0 < h) (hone : h ≤ 1) (hQ : 0 ≤ Q) (ha : 0 ≤ A)
    (hA : A ≤ A') (hD : D ≤ D') (j : ℕ)
    (hu : Mass q S (A*h⁻¹) (D*h^j) Q) :
    Mass q S (A'*(h^p)⁻¹) (D'*h^j) Q := by
  have hle : h^p ≤ h := by
    simpa using pow_le_pow_of_le_one hh.le hone hp
  exact hu.weaken hQ (mul_le_mul hA (one_div_le_one_div_of_le (by positivity) hle |>
    fun H => by simpa using H) (by positivity) (ha.trans hA))
    (mul_le_mul_of_nonneg_right hD (by positivity))

theorem both {m n : ℝ → Plane → ℝ} (hm : Smoothing m) (hn : Smoothing n)
    (θ β : 𝓢(Plane,ℂ)) (hk : HasCompactSupport (θ : Plane → ℂ))
    (hs : ∀ y, 2 < ‖y‖ → β y = 0) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ)
    (j : ℕ) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ p : ℕ, 1 ≤ p → ∀ A' D' : ℝ, A ≤ A' → D ≤ D' → ∀ q v : Signal,
        Mass (first m θ β ε h q) ((2*ε+δ)/h) (A'*(h^p)⁻¹) (D'*h^j) ‖q‖ ∧
        Mass (divided m n θ β ε h v) ((2*ε+δ)/h) (A'*(h^p)⁻¹) (D'*h^j) ‖v‖ := by
  obtain ⟨A,D,ha,hd₁,h₁⟩ := mass hm hm θ β hk hs he hd j
  obtain ⟨B,G,hb,_,h₂⟩ := mass hm hn θ β hk hs he hd j
  refine ⟨max A B,max D G,ha.trans (le_max_left _ _),hd₁.trans (le_max_left _ _),?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)),h₁,h₂,diagonal hm θ]
      with h hh h₀ h₃ h₄ h₅ p hp A' D' ha' hd' q v
  have hp' : 0 < h := hh
  have hone := (show h < 1 from h₀).le
  have heq : first m θ β ε h q = divided m m θ β ε h q := by
    ext x : 1
    rw [first,divided,h₅]
  rw [heq]
  exact ⟨increase hp hp' hone (norm_nonneg _) ha ((le_max_left _ _).trans ha')
    ((le_max_left _ _).trans hd') j (h₃ q),
    increase hp hp' hone (norm_nonneg _) hb ((le_max_right _ _).trans ha')
     ((le_max_right _ _).trans hd') j (h₄ v)⟩

#print axioms increase
#print axioms both
end Helmholtz.P1S4Budget
end
