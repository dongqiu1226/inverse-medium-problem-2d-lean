import Std

/-! The real inequalities for Lemma 3.1. They work without cancelling
the energy, which can vanish at intermediate times. -/
namespace Helmholtz.WaveWindow
open Std Lean.Grind Lean.Grind.OrderedRing

variable {R : Type u} [CommRing R] [LT R] [LE R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

-- Paper Lemma 3.1, lines 573–623. Classification C (proof for this application).
theorem upper_integrand {x y z : R} (h : (x-y)^2 ≤ z) :
    x^2 ≤ 2*(y^2 + z) := by
  have := sq_nonneg (a := x - 2*y)
  grind

-- Paper Lemma 3.1, lines 573–623. Classification C (proof for this application).
theorem lower_integrand {x y z : R} (h : (x-y)^2 ≤ z) :
    y^2 - 2*z ≤ 2*x^2 := by
  have := sq_nonneg (a := 2*x - y)
  grind

-- Paper Lemma 3.1, lines 573–623. Classification C (proof for this application).
theorem young_integrand {f g : R} (T D : R) (h : g^2 ≤ f^2) :
    2*T*D*g ≤ T^2*f^2 + D^2 := by
  have := sq_nonneg (a := T*g - D)
  have := mul_le_mul_of_nonneg_left h (sq_nonneg (a := T))
  grind

/-- D is the signed increment. The interval has length m at most T. -/
-- Paper Lemma 3.1, lines 573–623. Classification C (proof for this application).
theorem signed_increment {m T D A Y : R} (ht : 0 < T) (hm : m ≤ T)
    (he : A ≤ Y^2) (hi : 2*T*D*D ≤ T^2*A + m*D^2) :
    D^2 ≤ T * Y^2 := by
  have h₁ := mul_le_mul_of_nonneg_right hm (sq_nonneg (a := D))
  have h₂ := mul_le_mul_of_nonneg_left he (sq_nonneg (a := T))
  by_cases h : D^2 ≤ T*Y^2
  · exact h
  · have := mul_lt_mul_of_pos_left (show T*Y^2 < D^2 by grind) ht
    grind

/-- U and V are respectively the full and middle squared time integrals.
Only the cutoff Fourier estimate, not terminal observability, is an input. -/
-- Paper Lemma 3.1, lines 573–623. Classification C (proof for this application).
theorem absorb_window {T C e Y U V : R} (ht : 0 < T) (hc : 0 ≤ C)
    (large : 24*C ≤ T^2)
    (upper : U ≤ 2*T*(e^2 + T*Y^2))
    (lower : T*e^2 ≤ 6*V + 2*T^2*Y^2)
    (fourier : T^2*V ≤ C*(T^2*Y^2 + U)) :
    e^2 ≤ 6*T*Y^2 := by
  have ht₂ := mul_pos ht ht
  have ht₃ := mul_pos ht₂ ht
  have hp := mul_nonneg (Std.le_of_lt ht) (sq_nonneg (a := e))
  have hq := mul_nonneg (sq_nonneg (a := T)) (sq_nonneg (a := Y))
  have h₀ := mul_nonneg (sq_nonneg (a := T)) hq
  have h₁ := mul_le_mul_of_nonneg_left lower (sq_nonneg (a := T))
  have h₂ := mul_le_mul_of_nonneg_left upper hc
  have h₃ := mul_le_mul_of_nonneg_right large hp
  have h₄ := mul_le_mul_of_nonneg_right large hq
  by_cases h : e^2 ≤ 6*T*Y^2
  · exact h
  · have := mul_lt_mul_of_pos_left (show 6*T*Y^2 < e^2 by grind) ht₃
    grind

-- Paper Lemma 3.1, lines 573–623. Classification C (proof for this application).
theorem cutoff_square {T f r e B : R} (hT : 0 ≤ T) (hr : 0 ≤ r)
    (h : T*r ≤ T*f+B*e) :
    T^2*r^2 ≤ 2*T^2*f^2+2*B^2*e^2 := by
  have hx := mul_nonneg hT hr
  have hy := Std.le_trans hx h
  have h₁ := mul_le_mul_of_nonneg_left h hx
  have h₂ := mul_le_mul_of_nonneg_right h hy
  have := sq_nonneg (a := T*f-B*e)
  grind

-- Paper Lemma 3.1, lines 573–623. Classification C (proof for this application).
theorem cutoff_plancherel {T V U W D B M Y : R}
    (hm : V ≤ U^2) (hu : 0 ≤ U)
    (hf : U ≤ D*W)
    (hw : T^2*W^2 ≤ 2*T^2*Y^2 + 2*B^2*M)
    (hM : 0 ≤ M) :
    T^2*V ≤ 2*D^2*(1+B^2)*(T^2*Y^2 + M) := by
  have h₁ := mul_le_mul_of_nonneg_left hf hu
  have h₂ := mul_le_mul_of_nonneg_right hf (Std.le_trans hu hf)
  have h₃ := mul_le_mul_of_nonneg_left
    (show V ≤ D^2*W^2 by grind) (sq_nonneg (a := T))
  have h₄ := mul_le_mul_of_nonneg_left hw (sq_nonneg (a := D))
  have h₅ := mul_nonneg (sq_nonneg (a := D)) hM
  have h₆ := sq_nonneg (a := D*B*T*Y)
  grind

#print axioms cutoff_square
#print axioms cutoff_plancherel
#print axioms upper_integrand
#print axioms lower_integrand
#print axioms young_integrand
#print axioms signed_increment
#print axioms absorb_window

end Helmholtz.WaveWindow
