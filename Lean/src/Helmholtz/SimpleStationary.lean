import Std

/-!
# Squared finite-regularity stationary phase, lines 1845–1848

x and y are the real leading and first correction coefficients after
division by the oscillatory scale. The unit complex number (p,q) is the
common phase. The two real coordinates (r,s) contain the normalized
remainder. E represents 𝔟/λ + 1/k. No sign is imposed on x or y.
-/

namespace Helmholtz.Simple.Stationary
open Lean.Grind Std Lean.Grind.OrderedRing
universe u
variable {R : Type u} [CommRing R]

theorem rotated_square {p q : R} (h : p ^ 2 + q ^ 2 = 1) (x y : R) :
    (p * x - q * y) ^ 2 + (q * x + p * y) ^ 2 = x ^ 2 + y ^ 2 := by
  have := congrArg (fun z => z * (x ^ 2 + y ^ 2)) h
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem weighted_pair {u v r s C E : R}
    (hE : 0 ≤ E) (hu : u ^ 2 + v ^ 2 ≤ 2 * C ^ 2)
    (hr : r ^ 2 + s ^ 2 ≤ (C * E) ^ 2) :
    -(3 * C ^ 2 * E) ≤ 2 * (u * r + v * s) ∧
    2 * (u * r + v * s) ≤ 3 * C ^ 2 * E := by
  rcases PartialOrder.le_iff_lt_or_eq.mp hE with h | h
  · have h₁ := mul_le_mul_of_nonneg_left hu (sq_nonneg (a := E))
    constructor
    · rcases LinearOrder.trichotomy (-(3 * C ^ 2 * E)) (2 * (u * r + v * s)) with h' | h' | h'
      · exact Preorder.le_of_lt h'
      · exact h' ▸ Std.le_refl _
      have := mul_lt_mul_of_pos_left h' h
      have := sq_nonneg (a := E * u + r)
      have := sq_nonneg (a := E * v + s)
      grind
    · rcases LinearOrder.trichotomy (2 * (u * r + v * s)) (3 * C ^ 2 * E) with h' | h' | h'
      · exact Preorder.le_of_lt h'
      · exact h' ▸ Std.le_refl _
      have := mul_lt_mul_of_pos_left h' h
      have := sq_nonneg (a := E * u - r)
      have := sq_nonneg (a := E * v - s)
      grind
  · subst E
    have hr₀ : r = 0 := by
      by_cases h : r = 0
      · exact h
      have := sq_pos h
      have := sq_nonneg (a := s)
      grind
    have hs₀ : s = 0 := by
      by_cases h : s = 0
      · exact h
      have := sq_pos h
      have := sq_nonneg (a := r)
      grind
    subst r
    subst s
    grind

/-- Both signs of the squared-modulus error. This gives the numerical
constant 7 before the prefactor 2π/λ. -/
theorem squared_expansion {p q r s C x y E : R}
    (hunit : p ^ 2 + q ^ 2 = 1) (hE : 0 ≤ E) (hE' : E ≤ 3)
    (hx : x ^ 2 ≤ C ^ 2) (hy : y ^ 2 ≤ C ^ 2) (hy' : y ^ 2 ≤ C ^ 2 * E)
    (hr : r ^ 2 + s ^ 2 ≤ (C * E) ^ 2) :
    let d := (p * x - q * y + r) ^ 2 + (q * x + p * y + s) ^ 2 - x ^ 2
    (-(7 * C ^ 2 * E) ≤ d ∧ d ≤ 7 * C ^ 2 * E) := by
  have he := rotated_square hunit x y
  have h₀ : (p * x - q * y) ^ 2 + (q * x + p * y) ^ 2 ≤ 2 * C ^ 2 := by grind
  obtain ⟨hl, hu⟩ := weighted_pair hE h₀ hr
  have hn := mul_nonneg (sq_nonneg (a := C)) hE
  have h₁ := mul_le_mul_of_nonneg_right hE' hn
  have := sq_nonneg (a := y)
  have := sq_nonneg (a := r)
  have := sq_nonneg (a := s)
  grind

/-- Remove the comparison error in the positive quadratic form of
Lemma 5.7. The variable E is the bound on the square root of the
quadratic form error. -/
theorem form_recovery {H Z A B c E : R}
    (hz : 0 ≤ Z) (he : 0 ≤ E)
    (h₁ : (c * H) ^ 2 ≤ A) (h₂ : B ≤ Z ^ 2) (h₃ : A - B ≤ E ^ 2) :
    c * H ≤ Z + E := by
  have hsum : 0 ≤ Z + E := by grind
  rcases LinearOrder.trichotomy (c * H) (Z + E) with h | h | h
  · exact Preorder.le_of_lt h
  · exact h ▸ Std.le_refl _
  have h₄ := mul_lt_mul_of_pos_left h (Preorder.lt_of_le_of_lt hsum h)
  have h₅ := mul_le_mul_of_nonneg_right (Preorder.le_of_lt h) hsum
  have h₆ := mul_nonneg hz he
  grind

#print axioms rotated_square
#print axioms weighted_pair
#print axioms squared_expansion
#print axioms form_recovery
end Helmholtz.Simple.Stationary
