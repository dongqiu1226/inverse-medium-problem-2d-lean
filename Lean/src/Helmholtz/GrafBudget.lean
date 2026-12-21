import Std

/- Scalar estimates of Lemma 3.2. All quantities are norms or constants.
The estimates avoid division by k, ‖H‖, and the truncation error. -/
namespace Helmholtz.GrafBudget
open Std Lean.Grind Lean.Grind.OrderedRing

variable {S : Type u} [CommRing S] [LT S] [LE S] [LawfulOrderLT S]
  [IsLinearOrder S] [OrderedRing S]

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem commutator {u a b c d e s : S} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha : a ≤ c*u) (hb : b ≤ d*u) (hs : s ≤ 2*a+b) (hu : u ≤ e) :
    s ≤ (2*c+d)*e := by
  have h₁ := mul_le_mul_of_nonneg_left hu hc
  have h₂ := mul_le_mul_of_nonneg_left hu hd
  grind

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem scattering_factor {k R M d v w t : S}
    (hk : 0 ≤ k) (hR : 0 ≤ R) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hm : v ≤ M*d) (hr : k*w ≤ R*v) (ht : t ≤ d+k^2*w) :
    t ≤ (1+R*M)*(1+k)*d := by
  have h₁ := mul_le_mul_of_nonneg_left hm hR
  have h₂ := mul_le_mul_of_nonneg_left (Std.le_trans hr h₁) hk
  have h₃ := mul_nonneg hk hd
  have h₄ := mul_nonneg (mul_nonneg hR hM) hd
  grind

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem homogeneous_lift {k B E L d t n z : S}
    (hk : 0 ≤ k) (hB : 0 ≤ B) (hE : 0 ≤ E) (ht : 0 ≤ t)
    (h : t ≤ L*(1+k)*d) (hn : n ≤ B*t) (hz : z ≤ E*(t+k^2*n)) :
    z ≤ E*(1+B)*L*(1+k)^3*d := by
  have h₁ := mul_le_mul_of_nonneg_left hn (sq_nonneg (a := k))
  have h₂ := mul_nonneg hB ht
  have h₃ := mul_nonneg hk ht
  have h₄ := mul_nonneg hk h₂
  have h₅ := mul_nonneg (sq_nonneg (a := k)) ht
  have h₆ : t+k^2*n ≤ (1+B)*(1+k)^2*t := by grind
  have h₇ := mul_le_mul_of_nonneg_left h (mul_nonneg
    (show 0 ≤ 1+B by grind) (sq_nonneg (a := 1+k)))
  have h₈ := mul_le_mul_of_nonneg_left (Std.le_trans h₆ h₇) hE
  grind

#print axioms commutator
#print axioms scattering_factor
#print axioms homogeneous_lift
end Helmholtz.GrafBudget
