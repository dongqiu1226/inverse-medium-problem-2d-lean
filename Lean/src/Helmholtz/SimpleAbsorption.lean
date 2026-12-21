import Std

/-!
# Absorption in the two small-data regimes, lines 1953–1980 and 2015–2018

No field operations are needed. Y is the scaled observation, T is the
spectral tail at the chosen cutoff and V is the divided H term. The
identity bV=H keeps the inverse cutoff explicit.
-/

namespace Helmholtz.Simple.Absorption
open Lean.Grind Std Lean.Grind.OrderedRing

universe u
variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem one_step {C H Y L : R}
    (h : H ≤ C * (Y + L)) (hL : 2 * C * L ≤ H) :
    H ≤ 2 * C * Y := by grind

theorem coarse {C H Y U W : R}
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (hint : U ≤ C * H) (hsmall : 2 * C ^ 2 * W ≤ 1)
    (hvar : H ≤ C * (Y + W * U)) :
    H ≤ 2 * C * Y := by
  refine one_step hvar ?_
  have := mul_le_mul_of_nonneg_left hint (mul_nonneg hC hW)
  have := mul_le_mul_of_nonneg_right hsmall hH
  grind

theorem fine {C H Y U L V T b : R}
    (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hstat : H ≤ C * (Y + L + U)) (hnl : 2 * C * L ≤ H)
    (hcut : U ≤ C * (V + T)) (hscale : b * V = H) (hsmall : 4 * C ^ 2 ≤ b) :
    H ≤ 4 * C * Y + 4 * C ^ 2 * T := by
  have := mul_le_mul_of_nonneg_left hcut hC
  have := mul_le_mul_of_nonneg_right hsmall hV
  grind

theorem maximum {Z D a : R} (hz : 0 ≤ Z)
    (hest : Z ≤ D + a * Z) (hsmall : 2 * a ≤ 1) :
    Z ≤ 2 * D := by
  have := mul_le_mul_of_nonneg_right hsmall hz
  grind

#print axioms one_step
#print axioms coarse
#print axioms fine
#print axioms maximum
end Helmholtz.Simple.Absorption
