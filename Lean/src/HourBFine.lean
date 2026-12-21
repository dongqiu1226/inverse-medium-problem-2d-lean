import HourBStationary
import Helmholtz.SimpleCutoffs

/-! main.tex 1962–1979 and 2005–2017. Separate the two uses of the
minimum in sharptransfer. In the maximum norm the coefficient of Z is
fixed before c, whereas the coefficient of the tail may depend on c. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data
open scoped Real
set_option maxHeartbeats 1000000

variable {k r t H X Z P V A T m R c u C B : ℝ}

def transferLoss (r t X Z : ℝ) :=
  t*r + X*Z/r + min (r*X) (r^((3:ℝ)/2)*Z)

theorem from_transfer_energy (hr : 0 < r) (hr' : r ≤ 1) (ht : 0 ≤ t)
    (hx : 0 ≤ X) (hz : 0 ≤ Z) (hv : 0 ≤ V) (ht' : 0 ≤ T)
    (hp : P ≤ T*transferLoss r t X Z)
    (hh : H ≤ V*(P+r^((1:ℝ)/2)*X)) :
    H ≤ V*(T+1)*(t*r + X*Z/r + r^((1:ℝ)/2)*X) := by
  have h₁ : r ≤ r^((1:ℝ)/2) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hr hr' (by norm_num : (1:ℝ)/2 ≤ 1)
  have h₂ : transferLoss r t X Z ≤ t*r + X*Z/r + r^((1:ℝ)/2)*X :=
    add_le_add le_rfl ((min_le_left _ _).trans (mul_le_mul_of_nonneg_right h₁ hx))
  refine hh.trans ?_
  rw [mul_assoc V,add_mul T,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (hp.trans (mul_le_mul_of_nonneg_left h₂ ht'))
    (le_add_of_nonneg_left (by positivity))) hv

def maxCost (A V T : ℝ) := A*(V*T+V+1)

theorem from_transfer_max (hr : 0 < r) (hR : 0 < R) (ht : 0 ≤ t)
    (hx : 0 ≤ X) (hz : 0 ≤ Z) (hH : 0 ≤ H)
    (hv : 0 ≤ V) (ha : 0 ≤ A) (ht' : 0 ≤ T)
    (hp : P ≤ T*transferLoss r t X Z)
    (hi : Z ≤ A*(V*(R^((3:ℝ)/2)*P + R*r*Z) + R^((1:ℝ)/2)*H + R^(-m))) :
    Z ≤ maxCost A V T * (R^((3:ℝ)/2)*(t*r) + R^((1:ℝ)/2)*H + R^(-m)) +
      maxCost A V T * (R^((3:ℝ)/2)*X/r + (R*r)^((3:ℝ)/2) + R*r)*Z := by
  have hp' := hp.trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (t*r + X*Z/r)) (min_le_right (r*X) (r^((3:ℝ)/2)*Z))) ht')
  have h₁ : A*(V*T) ≤ maxCost A V T := mul_le_mul_of_nonneg_left (by linarith) ha
  have h₂ : A*V ≤ maxCost A V T := mul_le_mul_of_nonneg_left
    (by linarith [mul_nonneg hv ht']) ha
  have h₃ : A ≤ maxCost A V T := le_mul_of_one_le_right ha
    (by linarith [mul_nonneg hv ht'])
  refine hi.trans ?_
  rw [Real.mul_rpow hR.le hr.le]
  calc
    _ ≤ A*(V*(R^((3:ℝ)/2)*(T*(t*r+X*Z/r+r^((3:ℝ)/2)*Z))+R*r*Z)+
          R^((1:ℝ)/2)*H+R^(-m)) := by gcongr
    _ = A*(V*T)*(R^((3:ℝ)/2)*(t*r)+(R^((3:ℝ)/2)*X/r+
          R^((3:ℝ)/2)*r^((3:ℝ)/2))*Z)+A*V*(R*r*Z)+A*(R^((1:ℝ)/2)*H+R^(-m)) := by ring
    _ ≤ maxCost A V T*(R^((3:ℝ)/2)*(t*r)+(R^((3:ℝ)/2)*X/r+
          R^((3:ℝ)/2)*r^((3:ℝ)/2))*Z)+maxCost A V T*(R*r*Z)+
          maxCost A V T*(R^((1:ℝ)/2)*H+R^(-m)) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity))
        (mul_le_mul_of_nonneg_right h₂ (by positivity)))
        (mul_le_mul_of_nonneg_right h₃ (by positivity))
    _ = _ := by ring

theorem cutoff_power {p : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (hu : 0 < u)
    (hp : 0 ≤ p) : (c/u)^p ≤ 1/u^p := by
  rw [Real.div_rpow hc.le hu.le]
  exact div_le_div_of_nonneg_right (Real.rpow_le_one hc.le hc' hp) (by positivity)

theorem rescale_fine (hc : 0 < c) (hc' : c ≤ 1) (hu : 0 < u) (hr : 0 < r)
    (ht : 0 ≤ t) (hx : 0 ≤ X) (hz : 0 ≤ Z) (hh : 0 ≤ H)
    (ha : 0 ≤ A) (hC : A ≤ C) (hB : A*(1+c^(-m)) ≤ B)
    (hi : Z ≤ A*((c/u)^((3:ℝ)/2)*(t*r)+(c/u)^((1:ℝ)/2)*H+(c/u)^(-m)) +
      A*((c/u)^((3:ℝ)/2)*X/r + (c/u*r)^((3:ℝ)/2)+c/u*r)*Z) :
    Z ≤ B*(t*r/u^((3:ℝ)/2)+H/u^((1:ℝ)/2)+u^m) +
      C*(c^((3:ℝ)/2)*X/(r*u^((3:ℝ)/2))+(c*r/u)^((3:ℝ)/2)+c*r/u)*Z := by
  have h₁ := cutoff_power hc hc' hu (by norm_num : (0:ℝ) ≤ 3/2)
  have h₂ := cutoff_power hc hc' hu (by norm_num : (0:ℝ) ≤ 1/2)
  have h₃ : (c/u)^(-m) = c^(-m)*u^m := by
    rw [Real.div_rpow hc.le hu.le,Real.rpow_neg hu.le,div_inv_eq_mul]
  have h₄ : (c/u)^((3:ℝ)/2)*X/r = c^((3:ℝ)/2)*X/(r*u^((3:ℝ)/2)) := by
    rw [Real.div_rpow hc.le hu.le]
    ring
  have h₅ : A ≤ B :=
    (le_mul_of_one_le_right ha (le_add_of_nonneg_right (by positivity))).trans hB
  have h₆ : A*c^(-m) ≤ B :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ha).trans hB
  refine hi.trans (add_le_add ?_ ?_)
  · rw [h₃]
    calc
      _ ≤ A*(1/u^((3:ℝ)/2)*(t*r)+1/u^((1:ℝ)/2)*H+c^(-m)*u^m) := by gcongr
      _ = A*(t*r/u^((3:ℝ)/2)+H/u^((1:ℝ)/2))+A*c^(-m)*u^m := by ring
      _ ≤ _ := by
        rw [mul_add B]
        exact add_le_add (mul_le_mul_of_nonneg_right h₅ (by positivity))
          (mul_le_mul_of_nonneg_right h₆ (by positivity))
  rw [h₄,show c/u*r=c*r/u by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) hz

def ProbeInverse (s : Survey) (a b : Medium) (m A : ℝ) :=
  ∃ p : MultiplierProbe s.D A, ∀ R : ℝ, 1 ≤ R →
    ∀ M : ℝ, 0 ≤ M → (∀ x : Plane, |s.response a b (p.test R x)| ≤ M) →
      uniformError a b ≤ A*(M+R^((1:ℝ)/2)*weakError a b+R^(-m))

theorem fine_output {s : Survey} {a b : Medium}
    (hk : 1 ≤ k) (ht : 0 ≤ t) (ha : 0 ≤ A) (hv : 0 ≤ V) (ht' : 0 ≤ T)
    (hi : ProbeInverse s a b m A)
    (hp : s.signal a b k ≤ T*transferLoss k⁻¹ t (energyError a b) (uniformError a b))
    (hs : weakError a b ≤ V*(s.signal a b k + k⁻¹^((1:ℝ)/2)*energyError a b) ∧
      ∀ p : MultiplierProbe s.D A, ∀ R : ℝ, 1 ≤ R → ∀ x : Plane,
        |s.response a b (p.test R x)| ≤
          V*(R^((3:ℝ)/2)*s.signal a b k + R*k⁻¹*uniformError a b)) :
    weakError a b ≤ V*(T+1)*(t*k⁻¹ + energyError a b*uniformError a b/k⁻¹ +
      k⁻¹^((1:ℝ)/2)*energyError a b) ∧
    ∀ R : ℝ, 1 ≤ R →
      uniformError a b ≤ maxCost A V T*(R^((3:ℝ)/2)*(t*k⁻¹) +
        R^((1:ℝ)/2)*weakError a b + R^(-m)) +
        maxCost A V T*(R^((3:ℝ)/2)*energyError a b/k⁻¹ +
          (R*k⁻¹)^((3:ℝ)/2) + R*k⁻¹)*uniformError a b := by
  have hk₀ := zero_lt_one.trans_le hk
  have hr := inv_pos.mpr hk₀
  have hx : 0 ≤ energyError a b := norm_nonneg _
  have hz : 0 ≤ uniformError a b := norm_nonneg _
  refine ⟨from_transfer_energy hr (inv_le_one_of_one_le₀ hk) ht hx hz hv ht' hp hs.1,?_⟩
  intro R hR
  obtain ⟨p,hp'⟩ := hi
  have hr' := zero_lt_one.trans_le hR
  have ho := s.signal_nonneg a b k
  exact from_transfer_max hr hr' ht hx hz (weak_nonneg a b) hv ha ht' hp
    (hp' R hR _ (by positivity) (hs.2 p R hR))

#print axioms fine_output
#print axioms rescale_fine
end Helmholtz.Simple.Upper
end
