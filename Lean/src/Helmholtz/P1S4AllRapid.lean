import Helmholtz.P1S4Interpolate

/-! Lemma 4.2, lines 895–898, C. Induction of the rapid
bounds through all spatial derivatives. The polynomial losses
are allowed to depend on the derivative order. -/
noncomputable section
open Set Filter Topology Metric Helmholtz.Data Helmholtz.Interfaces
open scoped ContDiff
namespace Helmholtz.P1S4Mean

def Jets (W : ℝ → ℝ → Pair → ℂ) (T : ℝ) : Prop :=
  (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T → ContDiff ℝ ∞ (W h t)) ∧
  ∀ j : ℕ, ∃ (k : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ t, |t| ≤ T → ∀ x, ‖iteratedFDeriv ℝ j (W h t) x‖ ≤ C*(h^k)⁻¹

theorem step {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h C D : ℝ} (hh : 0 < h)
    (hc : 0 < C) (hd : 0 < D) (j N k : ℕ) {f : E → F} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C*h^(N+(N+k)))
    (hb : ∀ x, ‖iteratedFDeriv ℝ (j+2) f x‖ ≤ D*(h^k)⁻¹)
    (x : E) :
    ‖iteratedFDeriv ℝ (j+1) f x‖ ≤ (D+2*C)*h^N := by
  have hf' : Differentiable ℝ (iteratedFDeriv ℝ j f) :=
    hf.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top j)
  have hg : Differentiable ℝ (iteratedFDeriv ℝ (j+1) f) :=
    hf.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top (j+1))
  have h₂ (u v) : ‖fderiv ℝ (iteratedFDeriv ℝ j f) u - fderiv ℝ (iteratedFDeriv ℝ j f) v‖ ≤
      D*(h^k)⁻¹ * ‖u-v‖ := by
    have he (z) : ‖fderiv ℝ (iteratedFDeriv ℝ (j+1) f) z‖ ≤ D*(h^k)⁻¹ := by
      rw [norm_fderiv_iteratedFDeriv]
      exact hb z
    have h₁ := (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hg z) (fun z _ => he z) (mem_univ v) (mem_univ u)
    rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,Function.comp_apply,
      ← dist_eq_norm,LinearIsometryEquiv.dist_map,dist_eq_norm] at h₁
    exact h₁
  rw [← norm_fderiv_iteratedFDeriv]
  refine (interpolation hf' (by positivity)
    (by positivity) (show 0 < h^(N+k) by positivity) h₂ ha x).trans_eq ?_
  rw [pow_add h N (N+k),pow_add h N k]
  field_simp

variable {W U : ℝ → ℝ → Pair → ℂ} {T : ℝ} {sep : ℝ → ℝ → Prop}

theorem Jets.rapid (hj : Jets W T) (hp : PointRapid W sep T) (j N : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T → sep h t →
      ∀ x, ‖iteratedFDeriv ℝ j (W h t) x‖ ≤ D*h^N := by
  induction j generalizing N with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero] using hp N
  | succ j ih =>
    obtain ⟨k,D,hD,h₁⟩ := hj.2 (j+2)
    obtain ⟨C,hC,h₂⟩ := ih (N+(N+k))
    refine ⟨D+2*C,by positivity,?_⟩
    filter_upwards [self_mem_nhdsWithin,hj.1,h₁,h₂] with h hh h₃ h₄ h₅ t ht hs x
    exact step hh hC hD j N k (h₃ t ht) (h₅ t ht hs) (h₄ t ht) x

theorem Jets.propagation (hj : Jets W T) (hp : PointRapid W sep T) (S : Set Pair)
    (hu : ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      ∀ x, ‖U h t x‖ ≤ C/h^2) :
    PropagationBounds U W sep S T := by
  refine ⟨hj.1.mono fun _ hs t ht _ _ _ => (hs t ht).contDiffAt,hu,?_⟩
  intro j N
  obtain ⟨D,hD,h₁⟩ := hj.rapid hp j N
  exact ⟨D,hD,h₁.mono fun _ h t ht hs x _ => h t ht hs x⟩

#print axioms step
#print axioms Jets.rapid
#print axioms Jets.propagation
end Helmholtz.P1S4Mean
end
