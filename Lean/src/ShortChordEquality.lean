import CubicWindow

/- Lemma 5.9. Both physical rays avoid a common interior support on
a fixed neighborhood of the boundary diagonal. We transfer their
actual minimizing costs in both directions. No bound on the value of
the reciprocal chord at the diagonal is used. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial
open Lines Lines.Endpoint BTwo
open CircleChart

variable {x y : Plane} {ε δ : ℝ} {g : Plane → ℝ}

theorem short_outside {T : ℝ} {X : ℝ → Plane}
    (hx : ‖x‖ = 1/3) (hd : ‖y-x‖ ≤ 1/8) (ht : T ∈ Ioc (0:ℝ) 2)
    (he : ε ≤ 1/2000) (h : ∀ t ∈ seg, ‖X (T*t)-chord x y t‖ ≤ 22*T*ε) :
    ∀ t ∈ seg, 1/8 < ‖X (T*t)‖ := by
  intro t hu
  have ha : ‖chord x y t-x‖ ≤ 1/8 := by
    rw [chord,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans hd
  have hb := norm_sub_norm_le (chord x y t) (X (T*t))
  rw [norm_sub_rev] at hb
  have hc := norm_sub_norm_le x (chord x y t)
  rw [norm_sub_rev] at hc
  linarith [h t hu,ht.2,mul_le_mul_of_nonneg_left he ht.1.le]

theorem same_cost_member (hc : cap g ε δ) (hle : ε ≤ δ) (hd : δ ≤ 1/2000)
    (hx : x ∈ K) (hy : y ∈ K) (hne : x ≠ y)
    (hb : ‖x‖ = 1/3) (hs : ‖y-x‖ ≤ 1/8)
    {n : Plane → ℝ} (he : ∀ z : Plane, 1/8 < ‖z‖ → n z = 1+g z) :
    IsLeast (values (fun z => 1+g z) x y) (optical (fun z => 1+g z) x y) ∧
      optical (fun z => 1+g z) x y ∈ values n x y := by
  obtain ⟨hm,hl,h₀,h₁,_,_,X,P,T,hj,ht⟩ := hc.ray hle hd hx hy hne
  have ho := short_outside (X := X) hb hs hj.1 (hle.trans hd)
    (fun t h => (chord_drift hm hl h₀ h₁ hj t h).1)
  obtain ⟨hp,hmin,hcost⟩ := hj.realization hm hl
  rw [ht]
  refine ⟨hmin,?_⟩
  have heq : (∫ t in (0:ℝ)..1, cost n (fun u => X (T*u)) t) = 2*T := by
    calc
      _ = ∫ _ in (0:ℝ)..1, 2*T := by
        apply intervalIntegral.integral_congr
        intro t h
        rw [uIcc_of_le zero_le_one] at h
        have hc' := hcost t h
        unfold cost at hc' ⊢
        rw [he _ (ho t h)]
        exact hc'
      _ = _ := by simp
  have hm' := hp.member n
  rwa [heq] at hm'

theorem short_equality (hc : cap g ε δ) (hn : cap (fun z => -g z) ε δ)
    (hle : ε ≤ δ) (hd : δ ≤ 1/2000)
    (hg : ∀ z : Plane, 1/8 < ‖z‖ → g z = 0)
    (hx : x ∈ K) (hy : y ∈ K) (hb : ‖x‖ = 1/3) (hs : ‖y-x‖ ≤ 1/8) :
    optical (fun z => 1+g z) x y = optical (fun z => 1+ -g z) x y := by
  by_cases h : x = y
  · subst y
    rw [optical_zero _ hx,optical_zero _ hx]
  obtain ⟨h₁,h₂⟩ := same_cost_member (n := fun z => 1+ -g z) hc hle hd hx hy h hb hs
    (fun z hz => by simp [hg z hz])
  obtain ⟨h₃,h₄⟩ := same_cost_member (n := fun z => 1+g z) hn hle hd hx hy h hb hs
    (fun z hz => by simp [hg z hz])
  exact le_antisymm (h₁.2 h₄) (h₃.2 h₂)

theorem profile_interior {c : ℝ} {r D : ℕ} {q : Plane → ℝ} {G : Plane → ℂ}
    (hc : 0 < c) (hc' : c < 1/32) (hw : AreaWitness c r D q G) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ N : ℝ, T ≤ N → ∀ a : ℝ, ∀ z : Plane, 1/8 < ‖z‖ →
      profile q N a z = 0 := by
  obtain ⟨H,_,h⟩ := profile_vertical_support hw.2.2.1
  refine ⟨max 1 (H/c),le_max_left _ _,?_⟩
  intro N hN a z hz
  have hp : 0 < N := zero_lt_one.trans_le ((le_max_left _ _).trans hN)
  have hv : H/N ≤ c := by
    rw [div_le_iff₀ hp,mul_comm]
    exact (div_le_iff₀ hc).mp ((le_max_right _ _).trans hN)
  by_contra hn
  have ht := subset_closure (show z ∈ Function.support (profile q N a) from hn)
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (show |z 0| ≤ c from
    profile_strip hw.2.2.2.1 N a ht) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) ((show |z 1| ≤ H/N from h N hp a ht).trans hv) 2
  rw [sq_abs] at h₁ h₂
  have h₃ := pow_le_pow_left₀ hc.le hc'.le 2
  have h₄ : ‖z‖^2 = (z 0)^2 + (z 1)^2 := by rw [plane_norm_square]
  nlinarith

#print axioms short_outside
#print axioms same_cost_member
#print axioms short_equality
#print axioms profile_interior
end Helmholtz.Concentration.Virial
end
