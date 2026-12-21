import Helmholtz.P1S4Gap

/-! Lemma 4.7, C. A localized kernel can be large only for
endpoint centers that match the reference flow. This uses the
actual conclusion of Lemma 4.2 rather than assuming a microlocal
support condition for the kernel. -/
noncomputable section
open Set Filter Topology Helmholtz.Data Helmholtz.P1Path Helmholtz.Interfaces
namespace Helmholtz.P1S4Reference

abbrev Family := ℝ → ℝ → Phase → ℂ

def LocalKernel (W : Family) (Ω : Set Plane) (T d : ℝ) (Φ : Flow)
    (p q : Phase) : Prop :=
  ∃ (Ψ : ℝ → Flow) (m : ℝ → Plane → ℝ) (b c : Kernel) (χ : ℝ → ℝ) (U : Family),
    Close Ψ Φ ∧ (∀ᶠ h in 𝓝[>] (0:ℝ), Local c p d h ∧ Local b q d h) ∧
    PropagationBounds U W (separatedAt m Ψ b c χ d) (Ω ×ˢ Ω) T

variable {Φ : Flow} {R T l r d : ℝ} {p q : Phase} {Ω : Set Plane} {W : Family}

theorem Window.large (hw : Window Φ R T l r d) (hT : 0 ≤ T) (hl : 0 < l) (hr : 0 < r)
    (hp : ‖p‖ ≤ R) (hp' : l ≤ ‖p.2‖) (hW : LocalKernel W Ω T d Φ p q) (N : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      ∀ z ∈ Ω, ∀ y ∈ Ω, D*h^N < ‖W h t (z,y)‖ → dist (Φ t p) q ≤ r := by
  obtain ⟨Ψ,m,b,c,χ,U,hc,h₁,h₂⟩ := hW
  obtain ⟨D,hD,h₃⟩ := h₂.2.2 0 N
  refine ⟨D,hD,?_⟩
  filter_upwards [hw.separates hc hT hl hr,h₁,h₃] with h h₄ h₅ h₆ t ht z hz y hy h₇
  by_contra! H
  have hsep := h₄ p q hp hp' t ht H m b c χ h₅.1 h₅.2
  apply h₇.not_ge
  simpa only [norm_iteratedFDeriv_zero] using h₆ t ht hsep (z,y) ⟨hz,hy⟩

theorem Window.finite (hw : Window Φ R T l r d) (hT : 0 ≤ T) (hl : 0 < l) (hr : 0 < r)
    {ι : Type} [Fintype ι] (P Q : ι → Phase) (W : ι → Family) (Ω : Set Plane)
    (hp : ∀ i, ‖P i‖ ≤ R) (hp' : ∀ i, l ≤ ‖(P i).2‖)
    (hW : ∀ i, LocalKernel (W i) Ω T d Φ (P i) (Q i)) (N : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i t, |t| ≤ T →
      ∀ z ∈ Ω, ∀ y ∈ Ω, D*h^N < ‖W i h t (z,y)‖ → dist (Φ t (P i)) (Q i) ≤ r := by
  choose D hD h₁ using fun i => hw.large hT hl hr (hp i) (hp' i) (hW i) N
  have hD' : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => (hD i).le
  refine ⟨1+∑ i, D i,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_all.mpr h₁] with h hh h₂ i t ht z hz y hy h₃
  have h₄ : D i ≤ ∑ j, D j :=
    Finset.single_le_sum (fun j _ => (hD j).le) (Finset.mem_univ i)
  exact h₂ i t ht z hz y hy ((mul_le_mul_of_nonneg_right
    (h₄.trans (le_add_of_nonneg_left zero_le_one)) (pow_nonneg (show 0 < h from hh).le _)).trans_lt h₃)

#print axioms Window.large
#print axioms Window.finite
end Helmholtz.P1S4Reference
end
