import GeArcNear

/-!
Lemma 5.6, lines 1795–1843. Classification C.
Uniform quadratic expansion for the real transformed amplitude.
The cube constant precedes both frequency and amplitude quantifiers.
The function q is needed only for closely spaced points.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {b M C R ρ r κ s : ℝ}

theorem middle_scaled (hF : FresnelLimit) (hb : 0 < b) (hc : JetBound b M C)
    (hc₀ : 0 < C) (hm : 0 ≤ M) (hR : 1 ≤ R) (hr : 0 < r)
    (hk : 1 ≤ |κ|) (hs : 0 < s) (ht : r ≤ width |κ|)
    {p : Amp b} (hp : Strong p M (width |κ|)) :
    |κ|^2*width |κ| * ‖p.wave κ - approximation κ (p.f 0) (p.h 0)‖ ≤
      mainCost b R M C / r * loss |κ| s := by
  have hl := zero_lt_one.trans_le hk
  have hd := width_pos hl
  have hd₁ := (powers_one hk).1.trans (powers_one hk).2
  have hx := large_real hF hb hc hc₀.le hm hd (hd₁.trans hR) hd
    zero_lt_one le_rfl (by ring) (width_scale hl) hk hp
  refine hx.trans (le_trans (b := mainCost b R M C) ?_ ?_)
  · rw [mul_one]
    exact add_le_add le_rfl (mul_le_of_le_one_left (polyCost_nonneg hb hm hc₀.le) hd₁)
  · rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    exact mul_le_mul_of_nonneg_left (ht.trans (loss_bounds hk hs).1)
      (mainCost_pos hb hR hm hc₀).le

theorem real_uniform (hF : FresnelLimit) (hb : 0 < b)
    (hm : 0 ≤ M) (hR : 1 ≤ R) (hr : 0 < r) :
    ∃ A : ℝ, 0 < A ∧ ∀ κ : ℝ, 1 ≤ |κ| → ∀ ρ ∈ Ioc (0:ℝ) R,
      ∀ s : ℝ, s = ρ*Real.sqrt |κ| → ∀ p : Amp b,
      (1 ≤ s ∨ r ≤ ρ → Strong p M ρ) →
      (s < 1 → ρ < r → ∃ q : Amp b, Strong q M 1 ∧ Weak (p.sub q) M ρ) →
      ∃ v : ℝ, |v| ≤ M ∧ |p.f 0| ≤ 2*M ∧
        |κ|^2*width |κ| * ‖p.wave κ - approximation κ (p.f 0) v‖ ≤ A*loss |κ| s := by
  let T := M + M/r
  have ht : M ≤ T := le_add_of_nonneg_right (by positivity)
  have ht₀ := hm.trans ht
  obtain ⟨C,hc₀,hc⟩ := jet_bound b T
  let D := mainCost b R T C
  have hd : 0 < D := mainCost_pos hb hR ht₀ hc₀
  refine ⟨max (2*D) (D/r),lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  intro κ hk ρ hρ s he p hp hq
  have hl := zero_lt_one.trans_le hk
  have hu := hρ.1
  have hs : 0 < s := by rw [he]; positivity
  have hh : 0 ≤ loss |κ| s := (width_pos hl).le.trans (loss_bounds hk hs).1
  rcases le_or_gt 1 s with hlarge|hsmall
  · have hg := hp (Or.inl hlarge)
    refine ⟨p.h 0,hg.1.2.2,by linarith only [hm,hg.1.1],?_⟩
    exact (large_scaled hF hb hc hc₀ ht₀ hu hρ.2 hR hk hlarge he (hg.mono ht)).trans
      (mul_le_mul_of_nonneg_right
        ((show D ≤ 2*D by linarith only [hd]).trans (le_max_left _ _)) hh)
  have hwidth := (small_scale hs hsmall.le hl he).2.2
  have hw := (powers_one hk).1.trans (powers_one hk).2
  rcases le_or_gt r ρ with hfar|hnear
  · have hg := hp (Or.inr hfar)
    refine ⟨p.h 0,hg.1.2.2,by linarith only [hm,hg.1.1],?_⟩
    exact (middle_scaled hF hb hc hc₀ ht₀ hR hr hk hs (hfar.trans hwidth)
      (hg.far hm hr hfar hw)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh)
  obtain ⟨q,ha,hc'⟩ := hq hsmall hnear
  refine ⟨q.h 0,ha.1.2.2,?_,?_⟩
  · have hz : |p.f 0 - q.f 0| ≤ M :=
      hc'.1.trans (mul_le_of_le_one_right hm (hwidth.trans hw))
    rw [show p.f 0 = (p.f 0 - q.f 0) + q.f 0 by ring,two_mul]
    exact (abs_add_le _ _).trans (add_le_add hz ha.1.1)
  · exact (near_scaled hF hb hc hc₀ ht₀ hR hu hk hs hsmall.le he
      (ha.mono ht) (hc'.mono hu.le ht)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hh)

#print axioms middle_scaled
#print axioms real_uniform
end Helmholtz.Simple.FiniteMorse.RealArc
end
