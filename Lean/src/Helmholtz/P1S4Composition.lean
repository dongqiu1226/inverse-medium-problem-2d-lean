import Helmholtz.P1S4Budget

/-! Lemma 4.7, C. Composition in a fixed compact subdomain. -/
noncomputable section
open Set Filter Topology Helmholtz.Data Helmholtz.Interfaces
open scoped ContDiff SchwartzMap
namespace Helmholtz.P1S4Budget

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem uniform_outer {f : E → F} {s K : Set E} (hs : IsOpen s) (hk : IsCompact K)
    (hi : K ⊆ s) (hf : ContDiffOn ℝ ∞ f s) (N : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i ≤ N, ∀ u ∈ K, ‖iteratedFDerivWithin ℝ i f s u‖ ≤ B := by
  have hb (j : ℕ) := hk.exists_bound_of_continuousOn
    ((hf.continuousOn_iteratedFDerivWithin (m:=j) (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤)) hs.uniqueDiffOn).mono hi)
  induction N with
  | zero =>
    obtain ⟨b,hb'⟩ := hb 0
    exact ⟨max 1 b,le_max_left _ _,fun j hj x hx => by
      obtain rfl := Nat.eq_zero_of_le_zero hj
      exact (hb' x hx).trans (le_max_right _ _)⟩
  | succ n ih =>
    obtain ⟨b,hb'⟩ := hb (n+1)
    obtain ⟨A,hA,h₁⟩ := ih
    refine ⟨max A b,hA.trans (le_max_left _ _),?_⟩
    intro i hi' u hu
    rcases Nat.eq_or_lt_of_le hi' with he|hlt
    · subst i
      exact (hb' u hu).trans (le_max_right _ _)
    · exact (h₁ i (by omega) u hu).trans (le_max_left _ _)

theorem Budget.compose {g : ℝ → Plane → E} (hg : Budget g)
    {f : E → F} {s K : Set E} (hs : IsOpen s) (hk : IsCompact K)
    (hi : K ⊆ s) (hf : ContDiffOn ℝ ∞ f s)
    (hK : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x, g h x ∈ K) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ContDiff ℝ ∞ (f ∘ g h) ∧
      ∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j (f ∘ g h) x‖ ≤ C*h^(-(39/40:ℝ)*(j:ℝ)) := by
  obtain ⟨B,hB,h₁⟩ := uniform_outer hs hk hi hf N
  obtain ⟨A,hA,h₂⟩ := hg.uniform N
  have ha := zero_lt_one.trans_le hA
  have hb := zero_lt_one.trans_le hB
  refine ⟨(N.factorial:ℝ)*B*A^N,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,hg.1,h₂,hK] with h hh h₃ h₄ h₅
  have hp : 0 < h := hh
  have hmap : MapsTo (g h) univ s := fun x _ => hi (h₅ x)
  refine ⟨contDiffOn_univ.mp (hf.comp h₃.contDiffOn hmap),?_⟩
  intro j hj x
  have hc := norm_iteratedFDerivWithin_comp_le hf h₃.contDiffOn (n:=j) (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))
    hs.uniqueDiffOn uniqueDiffOn_univ hmap (mem_univ x)
    (fun i hji => h₁ i (hji.trans hj) _ (h₅ x))
    (D:=A * h^(-(39/40:ℝ))) (fun i hi₀ hi₁ => by
      rw [iteratedFDerivWithin_univ]
      exact h₄ x i hi₀ (hi₁.trans hj))
  rw [iteratedFDerivWithin_univ,mul_pow,← Real.rpow_mul_natCast hp.le,← mul_assoc] at hc
  apply hc.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hb.le)
    (pow_le_pow_right₀ hA hj) (by positivity) (by positivity)) (by positivity)

#print axioms uniform_outer
#print axioms Budget.compose
end Helmholtz.P1S4Budget
end
