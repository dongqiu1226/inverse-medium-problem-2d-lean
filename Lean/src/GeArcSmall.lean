import GeArcThreshold

/-!
Lemma 5.6, lines 1832–1841. Classification C.
Write d = λ^{-1/2}, θ³ = ρ/d and split at a = d/θ.
The first boundary contribution uses the separate bound ρ |x|.
A uniform quadratic bound suffices for the second integration.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {a b d θ ρ M κ : ℝ} {f g h : Scalar}

theorem inner_linear (hb : 0 ≤ b) (hm : 0 ≤ M) (hr : 0 ≤ ρ)
    (hf : Twice f g h 0 b) (hp : ∀ x ∈ Icc 0 b, |f x| ≤ M*ρ*x) (κ : ℝ) :
    ‖osc κ 0 b f‖ ≤ M*ρ*b^2 := by
  have hd (x : ℝ) (hx : x ∈ Icc 0 b) : |f x| ≤ M*ρ*b :=
    (hp _ hx).trans (mul_le_mul_of_nonneg_left hx.2 (mul_nonneg hm hr))
  exact (arc_bound hb κ hf.1.cont hd).trans_eq (by ring)

theorem outer_linear (ha : 0 < a) (hab : a ≤ b) (hm : 0 ≤ M)
    (hf : Twice f g h a b) (hb : f b = 0) (hg : g b = 0)
    (hc : ∀ x ∈ Icc a b, quadratic f g h x M)
    (h₀ : |f a| ≤ M*ρ*a) (κ : ℝ) :
    |κ|^2 * ‖osc κ a b f‖ ≤ |κ| * (M*ρ) + 9*M/a := by
  have h₁ := (hc a ⟨le_rfl,hab⟩).next_bound ha
  have h₂ := twice_outer_bound ha hab hm hf hc κ
  have h₃ := mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).mpr h₀) (abs_nonneg κ)
  have h₄ := div_le_div_of_nonneg_right h₁ ha.le
  refine (two_outer ha hab κ hf hb hg).trans
    ((add_le_add (add_le_add h₃ h₄) h₂).trans_eq ?_)
  ring

theorem full_linear (hd : 0 < d) (hb : 0 ≤ b)
    (hm : 0 ≤ M) (ht : 0 < θ) (ht₁ : θ ≤ 1) (hρ : ρ = θ^3*d)
    (hf : Twice f g h 0 b) (he : f b = 0) (he' : g b = 0)
    (hc : ∀ x ∈ Icc 0 b, quadratic f g h x M)
    (hp : ∀ x ∈ Icc 0 b, |f x| ≤ M*ρ*x)
    (hk : |κ| * d^2 = 1) :
    |κ|^2*d*‖osc κ 0 b f‖ ≤ 11*M*θ := by
  let a := d/θ
  have ha : 0 < a := div_pos hd ht
  have hr : 0 ≤ ρ := by rw [hρ]; positivity
  have h₀ : |κ|^2*d*(M*ρ*a^2) = M*θ := by
    calc
      _ = M*θ*(|κ| * d^2)^2 := by
        rw [hρ]
        unfold a
        field_simp <;> ring
      _ = _ := by rw [hk]; ring
  have hinner (y : ℝ) (hy : y ∈ Icc 0 b) (hya : y ≤ a) :
      |κ|^2*d*‖osc κ 0 y f‖ ≤ M*θ := by
    have hs := Icc_subset_Icc (le_refl (0:ℝ)) hy.2
    have hu := inner_linear hy.1 hm hr (hf.mono hs) (fun _ hx ↦ hp _ (hs hx)) κ
    exact (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hy.1 hya 2) (mul_nonneg hm hr))) (by positivity)).trans_eq h₀
  rcases le_total b a with hba|hab
  · refine (hinner b ⟨hb,le_rfl⟩ hba).trans ?_
    nlinarith [mul_nonneg hm ht.le]
  have hs := Icc_subset_Icc ha.le (le_refl b)
  have h₂ := outer_linear ha hab hm (hf.mono hs) he he'
    (fun _ hx ↦ hc _ (hs hx)) (hp a ⟨ha.le,hab⟩) κ
  have h₃ : d * (|κ| * (M*ρ) + 9*M/a) ≤ 10*M*θ := by
    calc
      _ = M*θ^3*(|κ| * d^2)+9*M*θ := by
        rw [hρ]
        unfold a
        field_simp <;> ring
      _ ≤ _ := by
        have h₀ : θ^3 ≤ θ := by
          simpa only [pow_one] using pow_le_pow_of_le_one ht.le ht₁ (by decide : 1 ≤ (3:ℕ))
        rw [hk]
        nlinarith only [mul_le_mul_of_nonneg_left h₀ hm]
  rw [arc_join ha.le hab κ hf.1.cont]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  linarith only [hinner a ⟨ha.le,hab⟩ le_rfl,(mul_le_mul_of_nonneg_left h₂ hd.le).trans h₃]

#print axioms inner_linear
#print axioms outer_linear
#print axioms full_linear
end Helmholtz.Simple.FiniteMorse.RealArc
end
