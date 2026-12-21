import GeArcRemainder

/-!
Lemma 5.6, lines 1795–1842. Classification C.
Throughout d = |κ|^{-1/2}. The fixed polynomial error contributes
d after multiplication by |κ|² d. The variable amplitude contributes
θ. In the small regime its quadratic coefficient is not differentiated.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {b M C d θ ρ κ R : ℝ}

theorem wave_split {p q t : ℂ} {E H : ℝ}
    (hd : 0 < d) (hh : |κ|^2*d*‖p-q‖ ≤ E) (hc : |κ|^2*‖q-t‖ ≤ H) :
    |κ|^2*d*‖p-t‖ ≤ E + d*H := by
  have hx := norm_add_le (p-q) (q-t)
  rw [sub_add_sub_cancel] at hx
  apply (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ |κ|^2*d)).trans
  rw [mul_add]
  refine add_le_add hh ?_
  exact le_trans (le_of_eq (by ring : |κ|^2*d*‖q-t‖ = d*(|κ|^2*‖q-t‖)))
    (mul_le_mul_of_nonneg_left hc hd.le)

theorem large_real (hF : FresnelLimit) (hb : 0 < b) (hc : JetBound b M C)
    (hc₀ : 0 ≤ C) (hm : 0 ≤ M) (hr : 0 < ρ) (hR : ρ ≤ R)
    (hd : 0 < d) (ht : 0 < θ) (ht₁ : θ ≤ 1) (hρ : d = θ^2*ρ)
    (hk : |κ| * d^2 = 1) (hk₀ : 1 ≤ |κ|) {p : Amp b} (hp : Strong p M ρ) :
    |κ|^2*d*‖p.wave κ - approximation κ (p.f 0) (p.h 0)‖ ≤
      36*price R M C*θ + d*polyCost b M C := by
  let q := cap hb (p.f 0) (p.g 0) (p.h 0)
  have h₀ := cap_center hb (p.f 0) (p.g 0) (p.h 0)
  have hz : (p.sub q).f 0 = 0 ∧ (p.sub q).g 0 = 0 :=
    ⟨sub_eq_zero.mpr h₀.1.symm,sub_eq_zero.mpr h₀.2.1.symm⟩
  have hR₀ := hr.trans_le hR
  have hh := large_both hd hb.le (by unfold price; positivity : 0 ≤ price R M C)
    ht ht₁ hr hρ (p.sub q) hz (large_cost hb hc hc₀ hr hR hp) hk
  rw [sub_wave hb] at hh
  exact wave_split hd hh (polynomial_bound hF hb hc hp.1 hk₀)

theorem small_real (hF : FresnelLimit) (hb : 0 < b) (hc : JetBound b M C)
    (hc₀ : 0 ≤ C) (hm : 0 ≤ M) (hr : 0 < ρ) (hr₁ : ρ ≤ 1)
    (hd : 0 < d) (ht : 0 < θ) (ht₁ : θ ≤ 1) (hρ : ρ = θ^3*d)
    (hk : |κ| * d^2 = 1) (hk₀ : 1 ≤ |κ|) {p : Amp b} (hp : Weak p M ρ) :
    |κ|^2*d*‖p.wave κ - approximation κ (p.f 0) 0‖ ≤
      22*(M+C)*θ + d*polyCost b M C := by
  let q := cap hb (p.f 0) (p.g 0) 0
  have h₀ := cap_center hb (p.f 0) (p.g 0) 0
  have hz : (p.sub q).f 0 = 0 ∧ (p.sub q).g 0 = 0 :=
    ⟨sub_eq_zero.mpr h₀.1.symm,sub_eq_zero.mpr h₀.2.1.symm⟩
  have hh := small_both hd hb.le (add_nonneg hm hc₀) ht ht₁ hρ
    (p.sub q) hz (small_cost hb hc hm hr hr₁ hp) hk
  rw [sub_wave hb] at hh
  exact wave_split hd hh (polynomial_bound hF hb hc (hp.box_one hb hr hr₁ hm) hk₀)

theorem splice {p q r t : ℂ} {E H : ℝ}
    (hd : 0 < d) (hh : |κ|^2*d*‖(p-q) - (r-t)‖ ≤ E)
    (hc : |κ|^2*d*‖q-t‖ ≤ H) : |κ|^2*d*‖p-r‖ ≤ E+H := by
  rw [show p-r = ((p-q) - (r-t)) + (q-t) by ring]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add hh hc

#print axioms wave_split
#print axioms large_real
#print axioms small_real
#print axioms splice
end Helmholtz.Simple.FiniteMorse.RealArc
end
