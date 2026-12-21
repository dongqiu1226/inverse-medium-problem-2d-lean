import Helmholtz.P1S4CompareTransfer

/-! Lemma 4.7, C. Remove the four auxiliary Fourier masks
from the low-low integral. The order is chosen after the finite
collection of cutoff and propagation configurations. -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.Nontrapping Helmholtz.P1Path
open Helmholtz.P1S4Reference Helmholtz.P1S4Budget Helmholtz.P1S4LowLow
open Helmholtz.P1S4RawProp
open scoped SchwartzMap
namespace Helmholtz.P1S4Actual

set_option maxHeartbeats 1200000 in
theorem unmasked (Φ : Flow) (a : Point → ℝ)
    (hΦ : Continuous (Function.uncurry Φ))
    (hadd : ∀ s r x, Φ s (Φ r x) = Φ (s+r) x)
    (hrev : ∀ s x, Φ s (flip x) = flip (Φ (-s) x))
    {Z B : Set Phase} (T : ℝ) (hT : 0 ≤ T) (hz : IsCompact Z) (hb : IsCompact B)
    (he : ∀ z ∈ Z, ∃ E : ℝ, 0 < E ∧ ∀ u, ‖(Φ u z).2‖^2 / a (Φ u z).1 = E)
    {m n : ℝ → Plane → ℝ} (hm : Interfaces.Smoothing m) (hn : Interfaces.Smoothing n)
    (θ β : 𝓢(Plane,ℂ)) (hk : HasCompactSupport (θ : Plane → ℂ))
    (hβ : ∀ y, 2 < ‖y‖ → β y = 0) (R l : ℝ) (hl : 0 < l) :
    ∃ r d : ℝ, 0 < r ∧ 0 < d ∧ 8*d ≤ r ∧ ∀ ρ ε δ : ℝ, 0 < ε → 0 < δ →
      2*ρ + 2*Real.pi*(2*ε+δ) ≤ r → ∀ Ω : Set Plane, IsCompact Ω →
      tsupport (θ : Plane → ℂ) ⊆ Ω →
      ∀ {ι : Type} [Fintype ι] (K : ι → Config Z B Ω Φ T R l d r ρ),
      (∀ i, Prepared (K i)) →
      ∀ (p : ℕ), 2 ≤ p → ∀ M A : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i x (t : Times) (α : ℂ), (∀ j, |t j| ≤ T) →
      ‖α‖ ≤ A*(h^p)⁻¹ → ∀ q v : Signal,
      ‖original (K i) h x t α (first m θ β ε h q) (divided m n θ β ε h v)‖ ≤
        C*h^M*‖q‖*‖v‖ := by
  obtain ⟨r,hr,h₁⟩ := P1S4Box.estimate (Ω:=tsupport (θ : Plane → ℂ))
    Φ a hΦ hadd hrev T hz hb he
  obtain ⟨d,hw⟩ := window hΦ R T hl hr
  refine ⟨r,d,hr,hw.1,hw.2.2.2.1,?_⟩
  intro ρ ε δ he₀ hd hsmall Ω hΩ hi ι _ K hK p hp M A
  let j := 5*p
  let k := order M j
  obtain ⟨A₁,_,h₂⟩ := assemble K hw hT hl hr hΩ _ hi hp A
  obtain ⟨D₁,_,h₃⟩ := h₂ k
  obtain ⟨A₂,D₂,_,hd₂,h₄⟩ := both hm hn θ β hk hβ he₀ hd k
  obtain ⟨A₃,_,h₅⟩ := P1S4RawProp.finite
    (R:=fun i h U G => 0 ≤ U → 0 ≤ G → Compare (K i) h U G)
    (fun i => (hK i).compare)
  obtain ⟨D₃,_,h₆⟩ := h₅ k
  let D := max D₁ (max D₂ D₃)
  let W := max (max A₁ A₂) (max (max A A₃) D)
  have hd₀ : 0 ≤ D := hd₂.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hD : D ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  have hW := hd₀.trans hD
  refine ⟨13*(W^5*D),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)),h₃,h₄,h₆]
    with h hh h₀ h₇ h₈ h₉ i x t α ht hα q v
  have hh' : 0 < h := hh
  have hone := (show h < 1 from h₀).le
  have hj : 2 ≤ j := by unfold j; omega
  let U := W*(h^j)⁻¹
  let G := D*h^k
  have hu : 0 ≤ U := by unfold U; positivity
  have hg : 0 ≤ G := by unfold G; positivity
  have hu₁ : A₁*(h^j)⁻¹ ≤ U := mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)
  have hg₁ : D₁*h^k ≤ G := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hu₃ : A₃*(h^2)⁻¹ ≤ U := power_transfer hh' hone hj hW
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  have hg₃ : D₃*h^k ≤ G := mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  have hα' : ‖α‖ ≤ U := hα.trans (power_transfer hh' hone (by unfold j; omega) hW
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)))
  obtain ⟨hq,hv⟩ := h₈ j (by omega) W D
    ((le_max_right _ _).trans (le_max_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _)) q v
  obtain ⟨hq',hv'⟩ := P1S4Box.supports m n θ β ε h q v
  obtain ⟨F,hF⟩ := h₇ i x t ht α hα
  have H := h₁ h ρ ε δ U G _ _ hh' hsmall hu hg _ _ hq hv hq' hv' (F.enlarge hu₁ hg₁)
  have hcmp := h₉ U G hu₃ hg₃ i hu hg
  refine (hcmp.transfer hu hg (error_transfer hh' hone j k hW hd₀ hD) (norm_nonneg _)
    (norm_nonneg _) hq hv x t α hα' ((congrArg norm (hF _ _)).trans_le H)).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (losses hh' hone hW hd₀ j M) (norm_nonneg _))
      (norm_nonneg _)) (show (0:ℝ) ≤ 13 by norm_num)).trans_eq (by ring)

#print axioms unmasked
end Helmholtz.P1S4Actual
end
