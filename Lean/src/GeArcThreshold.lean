import GeArcMajorant

/-!
Lemma 5.6, lines 1803–1811. Classification C.
After the two integrations the remaining tail is split only once,
at d/θ. Below that scale the improved derivative estimate holds.
The joining point introduces no first boundary term.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {a b θ M κ : ℝ} {f g h : Scalar}

theorem split_tail (ha : 0 < a) (hab : a ≤ b)
    (hm : 0 ≤ M) (ht : 0 < θ) (ht₁ : θ ≤ 1)
    (hf : Twice f g h a b)
    (hc : ∀ x ∈ Icc a b, quadratic f g h x M)
    (hd : ∀ x ∈ Icc a b, x ≤ a/θ → quadratic f g h x (M*θ)) (κ : ℝ) :
    ‖osc κ a b (twice f g h)‖ ≤ 14*M*θ/a := by
  rcases le_total b (a/θ) with hl|hl
  · have h₀ := twice_outer_bound ha hab (mul_nonneg hm ht.le) hf
      (fun x hx ↦ hd _ hx (hx.2.trans hl)) κ
    apply h₀.trans
    apply div_le_div_of_nonneg_right _ ha.le
    nlinarith [mul_nonneg hm ht.le]
  · have h₁ : a ≤ a/θ :=
      (le_div_iff₀ ht).mpr (mul_le_of_le_one_right ha.le ht₁)
    have hs := Icc_subset_Icc (le_refl a) hl
    have hr := Icc_subset_Icc h₁ (le_refl b)
    have h₂ := twice_outer_bound ha h₁ (mul_nonneg hm ht.le) (hf.mono hs)
      (fun x hx ↦ hd _ (hs hx) hx.2) κ
    have h₃ := twice_outer_bound (div_pos ha ht) hl hm (hf.mono hr)
      (fun x hx ↦ hc _ (hr hx)) κ
    rw [arc_join h₁ hl κ (twice_cont ha hf)]
    refine (norm_add_le _ _).trans ((add_le_add h₂ h₃).trans_eq ?_)
    field_simp <;> ring
theorem inner_quadratic (hb : 0 ≤ b) (hm : 0 ≤ M)
    (hf : Twice f g h 0 b)
    (hc : ∀ x ∈ Icc 0 b, quadratic f g h x M) (κ : ℝ) :
    ‖osc κ 0 b f‖ ≤ M*b^3 := by
  have hd (x : ℝ) (hx : x ∈ Icc 0 b) : |f x| ≤ M*b^2 :=
    (hc _ hx).1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 2) hm)
  exact (arc_bound hb κ hf.1.cont hd).trans_eq (by ring)

theorem outer_quadratic (ha : 0 < a) (hab : a ≤ b)
    (hm : 0 ≤ M) (ht : 0 < θ) (ht₁ : θ ≤ 1)
    (hf : Twice f g h a b) (hb : f b = 0) (hg : g b = 0)
    (hc : ∀ x ∈ Icc a b, quadratic f g h x M)
    (hd : ∀ x ∈ Icc a b, x ≤ a/θ → quadratic f g h x (M*θ))
    (hk : |κ| * a^2 = 1) :
    |κ|^2 * ‖osc κ a b f‖ ≤ 17*M*θ/a := by
  have h₁ := hd a ⟨le_rfl,hab⟩
    ((le_div_iff₀ ht).mpr (mul_le_of_le_one_right ha.le ht₁))
  have h₂ := split_tail ha hab hm ht ht₁ hf hc hd κ
  have h₃ := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h₁.1 ha.le) (abs_nonneg κ)
  have h₄ := div_le_div_of_nonneg_right (h₁.next_bound ha) ha.le
  refine (two_outer ha hab κ hf hb hg).trans
    ((add_le_add (add_le_add h₃ h₄) h₂).trans_eq ?_)
  field_simp
  linear_combination M * hk

theorem full_quadratic (ha : 0 < a) (hb : 0 ≤ b)
    (hm : 0 ≤ M) (ht : 0 < θ) (ht₁ : θ ≤ 1)
    (hf : Twice f g h 0 b) (he : f b = 0) (he' : g b = 0)
    (hc : ∀ x ∈ Icc 0 b, quadratic f g h x M)
    (hd : ∀ x ∈ Icc 0 b, x ≤ a/θ → quadratic f g h x (M*θ))
    (hk : |κ| * a^2 = 1) :
    |κ|^2*a*‖osc κ 0 b f‖ ≤ 18*M*θ := by
  have h₁ : a ≤ a/θ := (le_div_iff₀ ht).mpr (mul_le_of_le_one_right ha.le ht₁)
  have h₀ : |κ|^2*a*(M*θ*a^3) = M*θ := by
    calc
      _ = M*θ*(|κ| * a^2)^2 := by ring
      _ = _ := by rw [hk]; ring
  have hinner (y : ℝ) (hy : y ∈ Icc 0 b) (hya : y ≤ a) :
      |κ|^2*a*‖osc κ 0 y f‖ ≤ M*θ := by
    have hs := Icc_subset_Icc (le_refl (0:ℝ)) hy.2
    have hu := inner_quadratic hy.1 (mul_nonneg hm ht.le) (hf.mono hs)
      (fun x hx ↦ hd x (hs hx) (hx.2.trans (hya.trans h₁))) κ
    exact (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hy.1 hya 3) (mul_nonneg hm ht.le))) (by positivity)).trans_eq h₀
  rcases le_total b a with hba|hab
  · refine (hinner b ⟨hb,le_rfl⟩ hba).trans ?_
    nlinarith [mul_nonneg hm ht.le]
  · have hs := Icc_subset_Icc ha.le (le_refl b)
    have h₂ := outer_quadratic ha hab hm ht ht₁ (hf.mono hs) he he'
      (fun _ hx ↦ hc _ (hs hx)) (fun _ hx ↦ hd _ (hs hx)) hk
    have h₃ := (le_div_iff₀ ha).mp h₂
    rw [arc_join ha.le hab κ hf.1.cont]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
    linarith only [hinner a ⟨ha.le,hab⟩ le_rfl,h₃]

#print axioms split_tail
#print axioms inner_quadratic
#print axioms outer_quadratic
#print axioms full_quadratic
end Helmholtz.Simple.FiniteMorse.RealArc
end
