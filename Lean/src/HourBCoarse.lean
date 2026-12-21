import HourBRayCut

/-! main.tex 1940–1956 and 1998–2004. Uniform upper constants for both
large-error cutoffs. The H^{-1/2} term remains in the energy estimate. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison
open scoped Real
set_option maxHeartbeats 1100000

def mixCost (m E A : ℝ) := max (splitScale m E) (max A (residualScale A))

def rayCost (m E A : ℝ) := 2*(A*mixCost m E A)

theorem add_tail {A B x y z : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    A*(B*(x+y)+y+z) ≤ A*(B+1)*(x+y+z) := by
  rw [mul_assoc A (B+1)]
  exact mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hb hz]) ha

theorem coarse_input {a b : Medium} {s : Survey}
    {m E k t A C J : ℝ} {p : RayMaps s A}
    (ha : 0 < A) (he : 0 < E) (hm : 5 ≤ m) (hk : 0 < k) (ht : k⁻¹ ≤ t)
    (hj : 0 < J) (hJ : negativeHalf (contrast a b) ≤ J*‖datum s a b‖)
    (hC : A ≤ C) (hC₁ : J*rayCost m E A ≤ C)
    (hC₂ : A*(rayCost m E A+1) ≤ C)
    (hx : energyError a b ≤ A)
    (hi : energyError a b^((11:ℝ)/10) ≤ A*weakError a b)
    (hs : SplitAt (period s.b) k (t+k⁻¹) m E (timeGap s a b))
    (hp : p.Estimates) (hq : p.OnPair a b m)
    (hsmall : C^2 * energyError a b^((1:ℝ)/15) ≤ 1/2) :
    CoarseInput m k⁻¹ t (weakError a b) (energyError a b) (uniformError a b) C := by
  have hb := zero_lt_one.trans (s.hd.trans s.hb)
  have hL : 0 ≤ period s.b := by unfold period; positivity
  have ht₀ := (inv_pos.mpr hk).trans_le ht
  have hx₀ : 0 ≤ energyError a b := norm_nonneg _
  have hh := weak_nonneg a b
  let M := mixCost m E A
  have hM : splitScale m E ≤ M := le_max_left _ _
  have hM₀ : A ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM₁ : residualScale A ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM' := ha.trans_le hM₀
  let B := rayCost m E A
  have hB : 0 ≤ B := by change 0 ≤ 2*(A*M); positivity
  have hs' := clipped_data hL hm hk he ht hM (time_period s a b) hs
  obtain ⟨hv,hu⟩ := RayMaps.three ha.le hM₀ hM₁ ht₀.le (inv_pos.mpr hk).le hx hi hs' hp hq
  refine ⟨hi.trans (mul_le_mul_of_nonneg_right hC hh),hsmall,?_,?_,?_⟩
  · refine hJ.trans ((mul_le_mul_of_nonneg_left hv hj.le).trans ?_)
    rw [← mul_assoc J]
    exact mul_le_mul_of_nonneg_right hC₁ (by positivity)
  · intro u hu₀ hu₁
    have hr := one_le_inv₀ hu₀ |>.mpr hu₁
    have hd := (hu u⁻¹ hr).1
    have hi' := (hq.inverse₂ u⁻¹ hr).trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hd le_rfl) le_rfl) ha.le)
    rw [Real.inv_rpow hu₀.le,inv_mul_eq_div,Real.inv_rpow hu₀.le,Real.rpow_neg hu₀.le,inv_inv] at hi'
    exact hi'.trans ((add_tail ha.le hB (by positivity) hh (by positivity)).trans
      (mul_le_mul_of_nonneg_right hC₂ (by positivity)))
  intro u hu₀ hu₁
  have hr := one_le_inv₀ hu₀ |>.mpr hu₁
  have hc := hq.inverseMax u⁻¹ hr
    (B*((u⁻¹)^((3:ℝ)/2)*(t*k⁻¹)+u⁻¹*t^(m+1)+(u⁻¹)^((1:ℝ)/2)*weakError a b))
    (by positivity) (hu u⁻¹ hr).2
  rw [Real.inv_rpow hu₀.le,inv_mul_eq_div,inv_mul_eq_div,Real.inv_rpow hu₀.le,
    inv_mul_eq_div,Real.inv_rpow hu₀.le,Real.rpow_neg hu₀.le,inv_inv] at hc
  refine hc.trans ((add_tail ha.le hB (by positivity) (by positivity) (by positivity)).trans ?_)
  rw [add_right_comm (t*k⁻¹/u^((3:ℝ)/2)) (t^(m+1)/u)]
  exact mul_le_mul_of_nonneg_right hC₂ (by positivity)

#print axioms coarse_input
end Helmholtz.Simple.Upper
end
