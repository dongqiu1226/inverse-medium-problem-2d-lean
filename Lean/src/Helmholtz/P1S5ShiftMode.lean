import Helmholtz.P1S5Signs
import Helmholtz.P1S5Semicircle
import Helmholtz.P1S5Rational

/-!
Class C. Lemma 5.9, source/main.tex 3102–3112.
Resolve the two coordinate derivatives into circular polarizations.
After positive projection all nonconstant modes cancel.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open Helmholtz.P1S5Slice MeasureTheory AddCircle Real
open scoped Classical ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1400000

def tone (l : ℤ) : Wave := fourier l

theorem tone_coefficient (v : Wave) (k l : ℤ) :
    fourierCoeff (tone k * v) l = fourierCoeff v (l-k) := by
  change (∫ x : Angle, fourier (-l) x * (fourier k x * v x) ∂haarAddCircle) =
    ∫ x : Angle, fourier (-(l-k)) x * v x ∂haarAddCircle
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_assoc,← fourier_add,show -l+k=-(l-k) by omega]

theorem coeff_plus (x y : Wave) (a : ℂ) (l : ℤ) :
    fourierCoeff (x+a • y : Wave) l = fourierCoeff x l + a * fourierCoeff y l :=
  (map_add (extract l) x (a • y)).trans
    (congrArg (extract l x + ·) (map_smul (extract l) a y))

theorem tone_pos (t : ℝ) :
    asReal (tone 1) t = (cos t:ℂ) + Complex.I*sin t := by
  have he := character (l:=-1) (s:=1) (n:=1) (by norm_num) t
  rw [neg_neg,Nat.cast_one,mul_one,osc_euler (Or.inl rfl),Complex.ofReal_one,mul_one] at he
  exact he

theorem tone_neg (t : ℝ) :
    asReal (tone (-1)) t = (cos t:ℂ) - Complex.I*sin t := by
  have he := character (l:=1) (s:=-1) (n:=1) (by norm_num) t
  rw [Nat.cast_one,mul_one,osc_euler (Or.inr rfl)] at he
  refine he.trans ?_
  push_cast
  ring

theorem even_zero (b : Wave) (hb : ∀ t, asReal b (t+π) = asReal b t) :
    fourierCoeff b 1 = 0 := by
  have he : shift b (π:Angle) = b := by
    ext x
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
    have h := hb t
    rw [asReal,AddCircle.coe_add] at h
    exact h
  have h := shift_coeff b (π:Angle) 1
  have h₁ : fourier 1 (π:Angle) = -1 := by
    change asReal (tone 1) π = _
    rw [tone_pos]
    simp
  rw [he,h₁,neg_one_mul] at h
  linear_combination h/2

def combination (x y : Wave) :=
  tone (-1) * (x+Complex.I • y) + tone 1 * (x+(-Complex.I) • y)

theorem combination_value (x y : Wave) (t : ℝ) :
    asReal (combination x y) t =
      2*((cos t:ℂ)*asReal x t + (sin t:ℂ)*asReal y t) := by
  change asReal (tone (-1)) t * (asReal x t+Complex.I * asReal y t) +
    asReal (tone 1) t * (asReal x t+(-Complex.I) * asReal y t) = _
  rw [tone_pos,tone_neg]
  ring_nf
  simp [Complex.I_sq]

#print axioms tone_coefficient
#print axioms coeff_plus
#print axioms tone_pos
#print axioms tone_neg
#print axioms even_zero
#print axioms combination_value
end Helmholtz.P1S5Angular
end
