import Std

/-!
# Interpolation for five derivatives

For Eⱼ = ∫ |∂ᵗⱼ w|², integration by parts gives the nonnegative quadratic
form ∫ |x ∂ᵗⱼ₋₁ w + y ∂ᵗⱼ₊₁ w|². The argument works over ordered
commutative rings, without dividing by any energy.
-/

namespace Helmholtz.Simple.Interpolation
open Lean.Grind Std Lean.Grind.OrderedRing

universe u
variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem cancel_positive {x y z : R} (hz : 0 < z) (h : z * x ≤ z * y) : x ≤ y := by
  rcases LinearOrder.trichotomy x y with hx | hx | hx
  · exact Preorder.le_of_lt hx
  · exact hx ▸ Std.le_refl _
  · exact False.elim (Preorder.not_ge_of_lt (mul_lt_mul_of_pos_left hx hz) h)

theorem energy_logconvex {a b c : R}
    (h : ∀ x y : R, 0 ≤ x ^ 2 * a + (-2 * x * y) * b + y ^ 2 * c) :
    b ^ 2 ≤ a * c := by
  have ha : 0 ≤ a := by have := h 1 0; grind
  have hc : 0 ≤ c := by have := h 0 1; grind
  rcases PartialOrder.le_iff_lt_or_eq.mp ha with h₁ | h₁
  · apply cancel_positive h₁
    have := h b a
    grind
  rcases PartialOrder.le_iff_lt_or_eq.mp hc with h₂ | h₂
  · apply cancel_positive h₂
    have := h c b
    grind
  subst a
  subst c
  have := h b 1
  grind

theorem advance {a b x y z : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : b * x ≤ a * y) (h' : y ^ 2 ≤ x * z) :
    b * y ≤ a * z := by
  rcases PartialOrder.le_iff_lt_or_eq.mp hy with h₁ | h₁
  · apply cancel_positive h₁
    have h₂ := mul_le_mul_of_nonneg_left h' hb
    have h₃ := mul_le_mul_of_nonneg_right h hz
    grind
  · subst y
    have := mul_nonneg ha hz
    grind

theorem order_five {a b c d e f : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h₁ : b ^ 2 ≤ a * c) (h₂ : c ^ 2 ≤ b * d)
    (h₃ : d ^ 2 ≤ c * e) (h₄ : e ^ 2 ≤ d * f) :
    b ^ 5 ≤ a ^ 4 * f := by
  have hbc := advance ha hb hc hd (x := b) (by grind) h₂
  have hbd := advance ha hb hd he hbc h₃
  have hbe := advance ha hb he hf hbd h₄
  have ha₂ := mul_nonneg ha ha
  have ha₃ := mul_nonneg ha₂ ha
  have h₅ : b ^ 3 ≤ a ^ 2 * d := by
    have := mul_le_mul_of_nonneg_left h₁ hb
    have := mul_le_mul_of_nonneg_left hbc ha
    grind
  have h₆ : b ^ 4 ≤ a ^ 3 * e := by
    have := mul_le_mul_of_nonneg_left h₅ hb
    have := mul_le_mul_of_nonneg_left hbd ha₂
    grind
  have := mul_le_mul_of_nonneg_left h₆ hb
  have := mul_le_mul_of_nonneg_left hbe ha₃
  grind

#print axioms cancel_positive
#print axioms energy_logconvex
#print axioms advance
#print axioms order_five
end Helmholtz.Simple.Interpolation
