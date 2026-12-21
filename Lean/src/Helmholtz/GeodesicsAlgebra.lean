import Std

/-!
Algebra in Appendix A, from the bending inequality to the curvature
iteration, and the short-time separation estimate of Lemma 4.4.
The statements hold for any linearly ordered commutative ring in Lean's
standard library. The roots and logarithms used in the manuscript are
described below at each invocation. No analytic inequality, geometric
existence theorem or approximation property is postulated here.
-/

namespace Helmholtz.Geodesics
open Lean.Grind Std
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Semiring.natCast

open OrderedRing

/-- The quartic form of Young's inequality by a sum of squares. -/
theorem quartic_young (u v : R) :
    4 * u^3 * v ≤ v^4 + 3 * u^4 := by
  have h₁ := sq_nonneg (a := v^2 - u^2)
  have h₂ := mul_nonneg (sq_nonneg (a := u)) (sq_nonneg (a := v - u))
  grind

/-- The loss from the trace is of order (mB)^(4/3), preserving one D term. -/
theorem curvature_dissipation {w u v dI : R} (hw : 1 ≤ w)
    (h : dI + 2 * v^4 ≤ w^3 * (u^2 + 4 * u^3 * v)) :
    dI + v^4 ≤ 4 * w^4 * (1 + u^4) := by
  have hp : 0 ≤ w := by grind [zero_lt_one]
  have hs : 0 ≤ w^3 := by
    have := mul_nonneg (sq_nonneg (a := w)) hp
    grind
  have ht : u^2 ≤ w * (1 + u^4) := by
    have h₂ := sq_nonneg (a := u^2 - 1)
    have h₃ := sq_nonneg (a := u)
    have h₄ := sq_nonneg (a := u^2)
    have h₅ := mul_le_mul_of_nonneg_right hw h₄
    grind
  have hx := mul_le_mul_of_nonneg_left ht hs
  have hy := quartic_young (w * u) v
  have hz := sq_nonneg (a := w^2)
  grind

/-- Here z stands for the squared supremum, q for √(I D), and J for I_{3m}. -/
theorem triple_moment {I D J z q : R} (hi : 0 ≤ I) (hz : 0 ≤ z)
    (hq : q^2 = I * D) (hbound : z ≤ 1 + 2*q) (hj : J ≤ I * z^2) :
    J ≤ 2 * I + 8 * I^2 * D := by
  have hs : z^2 ≤ 2 + 8 * (I * D) := by
    have h₁ := mul_le_mul_of_nonneg_right hbound hz
    have h₂ := mul_le_mul_of_nonneg_left hbound (show 0 ≤ 1 + 2*q by grind)
    have h₃ := sq_nonneg (a := 1 - 2*q)
    grind
  have h₄ := mul_le_mul_of_nonneg_left hs hi
  grind

#print axioms quartic_young
#print axioms curvature_dissipation
#print axioms triple_moment

/-- The step from the differential inequality with curvature to
(iterationcurv). Set w = (mB)^(1/3), u = I_m^(1/4), v = D_m^(1/4),
and z = ‖v_curve^(m/2)‖∞. The hypotheses are the pointwise arc bound
and the integrated evolution inequality after discarding nonpositive terms. -/
theorem curvature_control {w u v z dI : R} (hw : 1 ≤ w)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hbound : z^2 ≤ 1 + 2 * (u*v)^2)
    (hevol : dI + 2 * v^4 ≤ w^3 * u^2 * z) :
    dI + v^4 ≤ 4 * w^4 * (1 + u^4) := by
  have huv := mul_nonneg hu hv
  have hsup : z ≤ 1 + 4*u*v := by
    have hpos : 0 ≤ 1 + 4*u*v := by grind [zero_lt_one]
    have hsq := sq_nonneg (a := u*v)
    by_cases hle : z ≤ 1 + 4*u*v
    · exact hle
    · have hgt : 1 + 4*u*v < z := by grind
      have h₁ := mul_lt_mul_of_pos_left hgt (show 0 < z by grind)
      have h₂ := mul_le_mul_of_nonneg_right (Preorder.le_of_lt hgt) hpos
      grind
  have hp : 0 ≤ w := by grind [zero_lt_one]
  have hs : 0 ≤ w^3 := by
    have := mul_nonneg (sq_nonneg (a := w)) hp
    grind
  have ht := mul_le_mul_of_nonneg_left hsup (mul_nonneg hs (sq_nonneg (a := u)))
  apply curvature_dissipation hw
  grind

#print axioms curvature_control

/-- After integration take s = sup I_m, d = ∫D_m, X = X_{3m}, Y = Y_m.
The estimate uses no positive lower bound on the circumference. -/
theorem triple_integrated {T s d X Y : R} (hT : 0 ≤ T)
    (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hY : 1 + s + d ≤ Y) (hX : X ≤ 1 + 2*T*s + 8*s^2*d) :
    X ≤ (9 + 2*T) * Y^3 := by
  have h1 : 1 ≤ Y := by grind
  have hy : 0 ≤ Y := by grind [zero_lt_one]
  have hs' : s ≤ Y := by grind [zero_lt_one]
  have hd' : d ≤ Y := by grind [zero_lt_one]
  have hs2 : s^2 ≤ Y^2 := by
    have h₁ := mul_le_mul_of_nonneg_left hs' hs
    have h₂ := mul_le_mul_of_nonneg_right hs' hy
    grind
  have h1' : Y ≤ Y^3 := by
    have h₁ := mul_le_mul_of_nonneg_right h1 hy
    have h₂ := mul_le_mul_of_nonneg_right h1 (sq_nonneg (a := Y))
    grind
  have hm := mul_le_mul_of_nonneg_left (show s ≤ Y^3 by grind) hT
  have hn := mul_le_mul_of_nonneg_right hs2 hd
  have ho := mul_le_mul_of_nonneg_left hd' (sq_nonneg (a := Y))
  grind

#print axioms triple_integrated

/-- Unnormalized log moments X(j) = log X_{2·3^j}. In the manuscript,
a = log(4 C B²), b = 2 log 3 after enlarging C to absorb the factor
from triple_integrated. The affine correction gives an exact telescoping
majorant. No passage to the limit is needed to sum the iteration losses. -/
theorem log_iteration {X : Nat → R} {a b : R}
    (h : ∀ j : Nat, X (j+1) ≤ 3 * (X j + a + (j : R) * b)) (j : Nat) :
    4 * X j + 6 * a + (6 * (j : R) + 3) * b ≤
      (3 : R) ^ j * (4 * X 0 + 6 * a + 3 * b) := by
  induction j with
  | zero =>
    rw [Semiring.natCast_zero, Semiring.pow_zero]
    grind
  | succ j ih =>
    have hj := h j
    rw [Semiring.natCast_succ, Semiring.pow_succ]
    grind

#print axioms log_iteration

/-- After division by 8·3^j, the logs of all moment roots are at most
X(0)/2 + 3a/4 + 3b/8. -/
theorem log_uniform {X : Nat → R} {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ j : Nat, X (j+1) ≤ 3 * (X j + a + (j : R) * b)) (j : Nat) :
    4 * X j ≤ (3 : R) ^ j * (4 * X 0 + 6 * a + 3 * b) := by
  have hi := log_iteration h j
  have hj := OrderedRing.natCast_nonneg (R := R) (a := j)
  have hk := OrderedRing.mul_nonneg hj hb
  grind

#print axioms log_uniform

/-- Lemma 4.4, lines 1003–1010. Put u = |t| and L = u + |x-y|.
The first backward path has speed bounded by M. Each position has
an error bounded by A u² + εL. The angle condition gives |v₁+v₂| ≥ c.
The two necessary scalar distance bounds are then inconsistent. -/
theorem short_separation {L u M A c ε : R} (hL : 0 < L)
    (hu : 0 ≤ u) (hM : 0 ≤ M) (hc : 0 < c)
    (hu₁ : A * u ≤ 1) (hu₂ : 4 * A * u ≤ c) (hs : 2 * ε ≤ 1)
    (he : 8 * (2+M) * ε < c)
    (hfirst : L ≤ (1+M) * u + A * u^2 + ε * L)
    (hboth : c * u ≤ 2 * (A * u^2 + ε * L)) : False := by
  have h₁ : L ≤ 2 * (2+M) * u := by
    have h₁₁ := mul_le_mul_of_nonneg_right hu₁ hu
    have h₁₂ := mul_le_mul_of_nonneg_right hs (Preorder.le_of_lt hL)
    grind
  have h₂ : c * u ≤ 4 * ε * L := by
    have h₂₁ := mul_le_mul_of_nonneg_right hu₂ hu
    grind
  have h₃ := mul_le_mul_of_nonneg_left h₁ (Preorder.le_of_lt hc)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2+M by grind [zero_lt_one])
  have h₅ := mul_lt_mul_of_pos_right he hL
  grind

/-- Small loop branch of (bend). Put p = π, s = length, b = ∫κ²,
q = √(s b). A bound on total turning forces s b ≥ π² for C s ≤ π. -/
theorem turning_lower {p s b q C : R} (hp : 0 < p)
    (ht : 2*p ≤ q + C*s) (hq : q^2 = s*b) (hs : C*s ≤ p) :
    p^2 ≤ s*b := by
  have h₁ : p ≤ q := by grind
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Preorder.le_of_lt hp)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ q by grind)
  grind

/-- Twice the Hessian of the regularized maximum on a tangent vector.
Here w = ω', q = ω'', v = d(b-P) applied to the vector. -/
theorem smooth_max_hessian {B P w q v c : R} (hB : c ≤ B) (hP : c ≤ P)
    (hw₁ : -1 ≤ w) (hw₂ : w ≤ 1) (hq : 0 ≤ q) :
    2 * c ≤ (1 + w)*B + (1 - w)*P + q*v^2 := by
  have h₁ := mul_le_mul_of_nonneg_left hB (show 0 ≤ 1 + w by grind)
  have h₂ := mul_le_mul_of_nonneg_left hP (show 0 ≤ 1 - w by grind)
  have h₃ := mul_nonneg hq (sq_nonneg (a := v))
  grind

#print axioms short_separation
#print axioms turning_lower
#print axioms smooth_max_hessian

end Helmholtz.Geodesics
