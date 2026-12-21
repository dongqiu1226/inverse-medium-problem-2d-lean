import Std

/-!
# Test resolvent and endpoint energy estimates

The ordered-ring argument of lines 583–606 is independent of the model of
the real numbers. Here v is the weighted norm, g is the gradient norm,
w is the absolute frequency and f is the residual norm. P and R are the
Poincaré constant and the high-frequency cut-off resolvent constant.
-/
namespace Helmholtz.Continuation

open Std Lean.Grind Lean.Grind.OrderedRing

variable {S : Type u} [CommRing S] [LE S] [LT S]
  [LawfulOrderLT S] [IsLinearOrder S] [OrderedRing S]

/-- Poincaré handles the low-frequency part without dividing by w.
At high frequency only the bound on w*v is used. -/
theorem frequency_split {v g w f P R : S}
    (hg : 0 ≤ g) (hw : 0 ≤ w) (hf : 0 ≤ f) (hR : 0 ≤ R)
    (poincare : v ≤ P*g)
    (resolvent : 1 < 2*w*P → w*v ≤ R*f) :
    2*(w*v) ≤ g + 2*(R*f) := by
  by_cases low : 2*w*P ≤ 1
  · have h₁ := mul_le_mul_of_nonneg_left poincare hw
    have h₂ := mul_le_mul_of_nonneg_right low hg
    have h₃ := mul_nonneg hR hf
    grind
  · have h := resolvent (by grind)
    grind

#print axioms frequency_split
/-- Green's inequality and the preceding split give gradient control.
The argument covers a vanishing residual and does not cancel g. -/
theorem gradient_control {v g w f P R : S}
    (hv : 0 ≤ v) (hg : 0 ≤ g) (hw : 0 ≤ w) (hf : 0 ≤ f)
    (hP : 0 ≤ P) (hR : 0 ≤ R)
    (green : g^2 ≤ f*v + (w*v)^2)
    (poincare : v ≤ P*g)
    (resolvent : 1 < 2*w*P → w*v ≤ R*f) :
    g ≤ 2*(P+R)*f := by
  have split := frequency_split hg hw hf hR poincare resolvent
  have hPf := mul_nonneg hP hf
  have hRf := mul_nonneg hR hf
  have h₁ := mul_le_mul_of_nonneg_left poincare hf
  have h₂ := mul_le_mul_of_nonneg_left split (mul_nonneg hw hv)
  have h₃ := mul_le_mul_of_nonneg_right split hg
  have h₄ := mul_le_mul_of_nonneg_right split hRf
  by_cases ok : g ≤ 2*(P+R)*f
  · exact ok
  · have hbig : 2*(P+R)*f < g := by grind
    have hpos : 0 < g := by grind
    have h₅ := mul_lt_mul_of_pos_right hbig hpos
    have h₆ := mul_le_mul_of_nonneg_right (show 2*(R*f) ≤ g by grind) hRf
    have h₇ := mul_le_mul_of_nonneg_right (show 2*(R*f) ≤ g by grind) hg
    grind

/-- Uniform estimate (testres) at every frequency including w = 0. -/
theorem test_resolvent {v g w f P R : S}
    (hv : 0 ≤ v) (hg : 0 ≤ g) (hw : 0 ≤ w) (hf : 0 ≤ f)
    (hP : 0 ≤ P) (hR : 0 ≤ R)
    (green : g^2 ≤ f*v + (w*v)^2)
    (poincare : v ≤ P*g)
    (resolvent : 1 < 2*w*P → w*v ≤ R*f) :
    g + (1+w)*v ≤ ((2+P)*2*(P+R)+R)*f := by
  have h := gradient_control hv hg hw hf hP hR green poincare resolvent
  have h' := mul_le_mul_of_nonneg_left h hP
  have hs := frequency_split hg hw hf hR poincare resolvent
  grind

#print axioms gradient_control
#print axioms test_resolvent
/-- Time-cutoff terms. Here r²=T, E is the space-time energy norm,
e the terminal energy, Y the forcing norm, f the cut-off residual norm.
The two extra terms have factors T⁻¹ and T⁻² before rescaling. -/
theorem cutoff_commutator {r E e Y f f₁ f₂ B₁ B₂ P : S}
    (hr : 1 ≤ r) (hE : 0 ≤ E) (hP : 0 ≤ P)
    (h₁ : 0 ≤ B₁) (h₂ : 0 ≤ B₂)
    (energy : E ≤ r*(e+r*Y)) (forcing : f ≤ Y + f₁ + f₂)
    (first : r^2*f₁ ≤ 2*B₁*E) (second : r^4*f₂ ≤ P*B₂*E) :
    r*f ≤ r*Y + (2*B₁+P*B₂)*(e+r*Y) := by
  have hr' : 0 < r := by have := zero_lt_one (R := S); grind
  have hr₂ := mul_pos hr' hr'
  have h₀ := mul_le_mul_of_nonneg_left hr (Std.le_of_lt hr')
  have h₃ := mul_le_mul_of_nonneg_right
    (show 1 ≤ r*r by grind) (mul_nonneg (mul_nonneg hP h₂) hE)
  have h₄ : r^2*f₂ ≤ P*B₂*E := by
    by_cases h : r^2*f₂ ≤ P*B₂*E
    · exact h
    · have h' := mul_lt_mul_of_pos_left
        (show P*B₂*E < r^2*f₂ by grind) hr₂
      grind
  have h₅ := mul_le_mul_of_nonneg_left energy (mul_nonneg hP h₂)
  have h₆ := mul_le_mul_of_nonneg_left energy h₁
  have h₇ := mul_le_mul_of_nonneg_left forcing (Std.le_of_lt hr₂)
  by_cases h : r*f ≤ r*Y + (2*B₁+P*B₂)*(e+r*Y)
  · exact h
  · have h' := mul_lt_mul_of_pos_left
      (show r*Y + (2*B₁+P*B₂)*(e+r*Y) < r*f by grind) hr'
    grind

/-- Absorb the terminal contribution by choosing T large once and for all.
The middle third enters only through the lower bound for the cut-off
energy U. The estimate remains valid when the forcing vanishes. -/
theorem endpoint_energy {r e Y f U C B : S}
    (hr : 1 ≤ r) (he : 0 ≤ e) (hY : 0 ≤ Y) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (large : 4*C*B ≤ r^2) (middle : r*e ≤ 2*U + r^2*Y)
    (plancherel : U ≤ C*f) (commutator : r*f ≤ r*Y + B*(e+r*Y)) :
    e ≤ (4*C*(1+B)+2*r)*Y := by
  have hr' : 0 < r := by have := zero_lt_one (R := S); grind
  have hr₂ := mul_pos hr' hr'
  have h₁ := mul_le_mul_of_nonneg_right large he
  have h₂ := mul_le_mul_of_nonneg_left middle (Std.le_of_lt hr')
  have h₃ := mul_le_mul_of_nonneg_left plancherel (Std.le_of_lt hr')
  have h₄ := mul_le_mul_of_nonneg_left commutator hC
  have h₅ := mul_le_mul_of_nonneg_left hr (Std.le_of_lt hr')
  have h₆ := mul_le_mul_of_nonneg_right h₅ (mul_nonneg hC hY)
  have h₇ := mul_le_mul_of_nonneg_right h₅ (mul_nonneg hC (mul_nonneg hB hY))
  by_cases h : e ≤ (4*C*(1+B)+2*r)*Y
  · exact h
  · have h' := mul_lt_mul_of_pos_left
      (show (4*C*(1+B)+2*r)*Y < e by grind) hr₂
    grind

#print axioms cutoff_commutator
#print axioms endpoint_energy
end Helmholtz.Continuation

