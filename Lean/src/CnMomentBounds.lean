import CnMomentTime

/-!
Appendix A, lines 2787–2796. The time-integrated doubling inequality uses a differential inequality in which the dissipation cancels before integration. This avoids any endpoint regularity for its time integral.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet

def budget (A L X : ℝ) := 4*A*L*X

variable {f g : ℝ → ℝ} {A L T t B : ℝ}

theorem small_budget {X : ℝ} (hA : 1 ≤ A) (hL : 1 ≤ L) (hX : 1 ≤ X) :
    1 ≤ budget A L X := by
  unfold budget
  have h₁ := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 4) hA
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h₁ hL) hX

theorem reserve {X Y b : ℝ} (hA : 1 ≤ A) (hL : 1 ≤ L) (hX : 1 ≤ X)
    (hb : b ≤ A) (hT : t ≤ A) (hY : Y ≤ X-1) :
    (1+L)*(t+Y)+b ≤ budget A L X := by
  have hp := zero_lt_one.trans_le hA
  have hq := zero_lt_one.trans_le hL
  have hr := zero_lt_one.trans_le hX
  have hu : t+Y ≤ A*X := by
    nlinarith only [hT,hY,mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hX)]
  have hv := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1+L)
  have hw := mul_le_mul_of_nonneg_right (show 1+L ≤ 2*L by linarith)
    (by positivity : 0 ≤ A*X)
  have hx := le_mul_of_one_le_right hp.le (one_le_mul_of_one_le_of_one_le hL hX)
  unfold budget
  nlinarith only [hb,hv,hw,hx,hp]

theorem cost_bound (hA : 1 ≤ A) (hL : 1 ≤ L) (hT : T ≤ A)
    (hc : ContinuousOn f (Icc 0 T)) (hn : ∀ s ∈ Icc 0 T, 0 ≤ f s)
    (h₀ : f 0 ≤ A) (ht : t ∈ Icc 0 T)
    (hd : ∀ s ∈ Ioo 0 T, ∃ v, HasDerivAt f v s ∧ v ≤ L*(1+f s)) :
    f t ≤ budget A L (moment T f) := by
  have hT' := ht.1.trans ht.2
  have h₁ : totalMass T f t ≤ moment T f - 1 := by
    rw [moment,add_sub_cancel_left]
    exact mass_before hc ht hn
  have h₂ : 0 ≤ totalMass T f t := by
    rw [totalMass,prim]
    apply intervalIntegral.integral_nonneg_of_forall ht.1
    exact fun s ↦ hn _ (pin_mem hT' s)
  have hv := reserve hA hL (moment_one hc hT' hn) h₀ (ht.2.trans hT) h₁
  linarith only [integral_gain ht hc hd,hv,h₂,ht.1]

theorem combine {x y D v : ℝ} (hx : 0 ≤ x) (hB : x ≤ B) (hD : 0 ≤ D)
    (hy : y ≤ x*(1+x+D)) (hv : v+D ≤ L*(1+x)) :
    y+B*v ≤ B*(1+L)*(1+x) := by
  have hb := hx.trans hB
  nlinarith only [hy,mul_le_mul_of_nonneg_left hv hb,
    mul_le_mul_of_nonneg_right hB (show 0 ≤ 1+x+D by positivity)]

theorem moment_double (hA : 1 ≤ A) (hL : 1 ≤ L) (hT : T ≤ A) (ht : 0 ≤ T)
    (hc : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hn : ∀ s ∈ Icc 0 T, 0 ≤ f s) (h₀ : f 0 ≤ A)
    (hd : ∀ s ∈ Ioo 0 T, ∃ v D : ℝ, HasDerivAt f v s ∧ 0 ≤ D ∧
      v+D ≤ L*(1+f s) ∧ g s ≤ f s*(1+f s+D)) :
    moment T g ≤ 2*(budget A L (moment T f))^2 := by
  let B := budget A L (moment T f)
  have hX := moment_one hc ht hn
  have hB : 1 ≤ B := small_budget hA hL hX
  have hB' := zero_lt_one.trans_le hB
  have he (s : ℝ) (hs : s ∈ Ioo 0 T) :
      ∃ v, HasDerivAt f v s ∧ v ≤ L*(1+f s) := by
    obtain ⟨v,D,hv,hD,hy,_⟩ := hd s hs
    exact ⟨v,hv,by linarith⟩
  have h₁ : totalMass T g T + B*f T ≤ B*((1+L)*(T+totalMass T f T)+f 0) := by
    apply differential_gain ht hc hg
    intro s hs
    obtain ⟨v,D,hv,hD,hy,hg'⟩ := hd s hs
    have hi := Ioo_subset_Icc_self hs
    exact ⟨v,hv,combine (hn s hi) (cost_bound hA hL hT hc hn h₀ hi he) hD hg' hy⟩
  have h₂ : (1+L)*(T+totalMass T f T)+f 0 ≤ B := by
    exact reserve hA hL hX h₀ hT (by rw [moment,add_sub_cancel_left])
  change 1+totalMass T g T ≤ 2*B^2
  nlinarith only [h₁,hB,mul_le_mul_of_nonneg_left h₂ hB'.le,
    mul_nonneg hB'.le (hn T ⟨ht,le_rfl⟩)]

theorem base_point (hc : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T)
    (hd : ∀ s ∈ Ioo 0 T, ∃ v, HasDerivAt f v s ∧ v ≤ L*(1+f s)) :
    1+f t ≤ (1+f 0)*Real.exp (L*t) := by
  let H := fun s ↦ -((1+f s)*Real.exp (-(L*s)))
  have hExp : Continuous (fun s : ℝ => Real.exp (-(L*s))) := by fun_prop
  have hh : ContinuousOn H (Icc 0 T) :=
    ((continuousOn_const.add hc).mul hExp.continuousOn).neg
  have he : H 0 ≤ H t := by
    apply growth hh ht
    intro s hs
    obtain ⟨v,hv,hu⟩ := hd s hs
    refine ⟨_,((hv.const_add 1).mul ((hasDerivAt_id' s).const_mul L).neg.exp).neg,?_⟩
    simp only [Pi.neg_apply, mul_one]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (Real.exp_pos (-(L*s))).le]
  unfold H at he
  rw [mul_zero,neg_zero,Real.exp_zero,mul_one,neg_le_neg_iff,Real.exp_neg,
    ← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at he
  exact he

#print axioms small_budget
#print axioms reserve
#print axioms cost_bound
#print axioms combine
#print axioms moment_double
#print axioms base_point

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
