import GeArcLarge

/-!
Lemma 5.6, lines 1813–1842. Classification C.
The quadratic coefficient used for the reference phase is real.
The leading term is exactly the value of the actual amplitude.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {b M C R ρ r κ s : ℝ}

theorem Weak.mono {T : ℝ} {p : Amp b} (h : Weak p M ρ) (hr : 0 ≤ ρ) (hm : M ≤ T) :
    Weak p T ρ :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hm hr),fun x hx ↦
    ⟨(h.2 x hx).1.trans hm,(h.2 x hx).2.trans (mul_le_mul_of_nonneg_right hm hr)⟩⟩

theorem approximation_sub (κ a c v : ℝ) :
    approximation κ (a-c) 0 = approximation κ a v - approximation κ c v := by
  simp only [approximation,Complex.ofReal_sub,zero_div,Complex.ofReal_zero]
  ring

theorem reference_scaled (hF : FresnelLimit) (hb : 0 < b) (hc : JetBound b M C)
    (hc₀ : 0 < C) (hm : 0 ≤ M) (hR : 1 ≤ R) (hk : 1 ≤ |κ|) (hs : 0 < s)
    {q : Amp b} (hq : Strong q M 1) :
    |κ|^2*width |κ| * ‖q.wave κ - approximation κ (q.f 0) (q.h 0)‖ ≤
      mainCost b R M C * loss |κ| s := by
  have hl := zero_lt_one.trans_le hk
  have hu := large_real hF hb hc hc₀.le hm zero_lt_one hR (width_pos hl)
    (quart_pos hl) (powers_one hk).2 (by rw [mul_one,width_square hl]) (width_scale hl) hk hq
  obtain ⟨hd,ht,_,_⟩ := loss_bounds hk hs
  unfold mainCost
  rw [add_mul]
  exact hu.trans (add_le_add (mul_le_mul_of_nonneg_left ht
    (mul_nonneg (by norm_num) (price_pos hR hm hc₀).le))
    (by rw [mul_comm (polyCost b M C)]
        exact mul_le_mul_of_nonneg_right hd (polyCost_nonneg hb hm hc₀.le)))

theorem near_scaled (hF : FresnelLimit) (hb : 0 < b) (hc : JetBound b M C)
    (hc₀ : 0 < C) (hm : 0 ≤ M) (hR : 1 ≤ R) (hr : 0 < ρ)
    (hk : 1 ≤ |κ|) (hs : 0 < s) (hs₁ : s ≤ 1) (he : s = ρ*Real.sqrt |κ|)
    {p q : Amp b} (hq : Strong q M 1) (hp : Weak (p.sub q) M ρ) :
    |κ|^2*width |κ| * ‖p.wave κ - approximation κ (p.f 0) (q.h 0)‖ ≤
      2 * mainCost b R M C * loss |κ| s := by
  have hl := zero_lt_one.trans_le hk
  obtain ⟨ht,he',hr'⟩ := small_scale hs hs₁ hl he
  have hr₁ := hr'.trans ((powers_one hk).1.trans (powers_one hk).2)
  have hu := small_real hF hb hc hc₀.le hm hr hr₁ (width_pos hl) (excursion_pos hs)
    ht he' (width_scale hl) hk hp
  rw [sub_wave hb,show (p.sub q).f 0 = p.f 0 - q.f 0 by rfl,approximation_sub _ _ _ (q.h 0)] at hu
  have hx := splice (width_pos hl) hu (reference_scaled hF hb hc hc₀ hm hR hk hs hq)
  have hz : 22*(M+C) ≤ 36*price R M C := by
    unfold price
    nlinarith only [hm,hc₀,mul_le_mul_of_nonneg_right hR hc₀.le]
  obtain ⟨hd,_,hw,_⟩ := loss_bounds hk hs
  rw [two_mul (mainCost b R M C),add_mul]
  refine hx.trans (add_le_add ?_ le_rfl)
  unfold mainCost
  rw [add_mul]
  exact add_le_add (mul_le_mul hz hw (excursion_pos hs).le
    (mul_nonneg (by norm_num) (price_pos hR hm hc₀).le))
    (by rw [mul_comm (polyCost b M C)]
        exact mul_le_mul_of_nonneg_right hd (polyCost_nonneg hb hm hc₀.le))

#print axioms Weak.mono
#print axioms approximation_sub
#print axioms reference_scaled
#print axioms near_scaled
end Helmholtz.Simple.FiniteMorse.RealArc
end
