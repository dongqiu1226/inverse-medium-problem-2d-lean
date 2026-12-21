import GeArcTwoSides

/-!
Lemma 5.6, lines 1803–1841. Classification C.
A vanishing value and slope give pointwise quadratic control on each
initial segment. The bound on the second derivative is local.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {f g h : Scalar} {b θ d ρ M κ x : ℝ}

theorem First.rise (hf : First f g 0 b) (hf₀ : f 0 = 0)
    (hx : x ∈ Icc 0 b) (hc : ∀ y ∈ Icc (0:ℝ) x, |g y| ≤ M) :
    |f x| ≤ M*x := by
  rcases hx.1.eq_or_lt with h|h
  · simp [← h,hf₀]
  have hs := Icc_subset_Icc (le_refl (0:ℝ)) hx.2
  have hs' := hf.mono hs
  obtain ⟨c,hc',he⟩ := exists_deriv_eq_slope f h hs'.cont
    (fun t ht ↦ (hs'.1 t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  rw [(hs'.1 c (Ioo_subset_Icc_self hc')).deriv,hf₀,sub_zero,sub_zero] at he
  rw [← (eq_div_iff h.ne').mp he,abs_mul,abs_of_pos h]
  exact mul_le_mul_of_nonneg_right (hc c (Ioo_subset_Icc_self hc')) h.le

theorem Twice.flat (hf : Twice f g h 0 b) (hz : f 0 = 0 ∧ g 0 = 0)
    (hm : 0 ≤ M) (hx : x ∈ Icc 0 b) (hc : ∀ y ∈ Icc (0:ℝ) x, |h y| ≤ M) :
    quadratic f g h x M := by
  have hs := Icc_subset_Icc (le_refl (0:ℝ)) hx.2
  have hg (y : ℝ) (hy : y ∈ Icc (0:ℝ) x) : |g y| ≤ M*y :=
    hf.2.rise hz.2 (hs hy) (fun _ hv ↦ hc _ (Icc_subset_Icc le_rfl hy.2 hv))
  have ht : x ∈ Icc (0:ℝ) x := ⟨hx.1,le_rfl⟩
  refine ⟨?_,hg x ht,hc x ht⟩
  rw [sq,← mul_assoc]
  exact hf.1.rise hz.1 hx (fun y hy ↦
    (hg y hy).trans (mul_le_mul_of_nonneg_left hy.2 hm))

theorem large_half (hd : 0 < d) (hb : 0 ≤ b)
    (hm : 0 ≤ M) (ht : 0 < θ) (ht₁ : θ ≤ 1) (hr : 0 < ρ) (hρ : d = θ^2*ρ)
    (hf : Twice f g h 0 b) (hz : f 0 = 0 ∧ g 0 = 0) (he : f b = 0 ∧ g b = 0)
    (hc : ∀ x ∈ Icc 0 b, |h x| ≤ M ∧ ρ*|h x| ≤ M*x)
    (hk : |κ| * d^2 = 1) :
    |κ|^2*d*‖osc κ 0 b f‖ ≤ 18*M*θ := by
  refine full_quadratic hd hb hm ht ht₁ hf he.1 he.2 ?_ ?_ hk
  · exact fun x hx ↦ hf.flat hz hm hx (fun y hy ↦
      (hc y (Icc_subset_Icc le_rfl hx.2 hy)).1)
  intro x hx hx'
  refine hf.flat hz (mul_nonneg hm ht.le) hx ?_
  intro y hy
  have hy' : y ≤ θ*ρ := by
    refine hy.2.trans (hx'.trans (le_of_eq ?_))
    rw [hρ]
    field_simp
  apply le_of_mul_le_mul_left _ hr
  exact (hc y (Icc_subset_Icc le_rfl hx.2 hy)).2.trans
    ((mul_le_mul_of_nonneg_left hy' hm).trans_eq (by ring))

theorem small_half (hd : 0 < d) (hb : 0 ≤ b)
    (hm : 0 ≤ M) (ht : 0 < θ) (ht₁ : θ ≤ 1) (hρ : ρ = θ^3*d)
    (hf : Twice f g h 0 b) (hz : f 0 = 0 ∧ g 0 = 0) (he : f b = 0 ∧ g b = 0)
    (hc : ∀ x ∈ Icc 0 b, |h x| ≤ M ∧ |g x| ≤ M*ρ)
    (hk : |κ| * d^2 = 1) :
    |κ|^2*d*‖osc κ 0 b f‖ ≤ 11*M*θ := by
  refine full_linear hd hb hm ht ht₁ hρ hf he.1 he.2 ?_ ?_ hk
  · exact fun x hx ↦ hf.flat hz hm hx (fun y hy ↦
      (hc y (Icc_subset_Icc le_rfl hx.2 hy)).1)
  exact fun x hx ↦ hf.1.rise hz.1 hx (fun y hy ↦
    (hc y (Icc_subset_Icc le_rfl hx.2 hy)).2)

#print axioms First.rise
#print axioms Twice.flat
#print axioms large_half
#print axioms small_half
end Helmholtz.Simple.FiniteMorse.RealArc
end
