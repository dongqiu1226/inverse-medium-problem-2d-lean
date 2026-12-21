import Std

/-!
# Recovering the phase energy from the leading oscillations

For an endpoint pair in E₀ rotate both amplitudes by the inverse of the
second phase. The measured complex difference has real coordinates (x,y)
and the difference of lower-order terms has coordinates (r,s). The common
rotation is unitary. At the other endpoint pairs only the zero phase
difference is needed. All the estimates apply over ordered commutative
rings, and require no choice of branch for a complex logarithm.
-/

namespace Helmholtz.Simple.Phase
open Lean.Grind Std Lean.Grind.OrderedRing

universe u v
variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem normalize {a b c u v : R} (hc : 0 ≤ c) (ha : c ≤ a) (hb : c ≤ b)
    (hunit : u ^ 2 + v ^ 2 = 1) :
    c ^ 2 * ((u - 1) ^ 2 + v ^ 2) ≤ (a * u - b) ^ 2 + (a * v) ^ 2 := by
  have h₀ : c ^ 2 ≤ a * b := by
    have := mul_le_mul_of_nonneg_right ha hc
    have := mul_le_mul_of_nonneg_left hb (Std.le_trans hc ha)
    grind
  have h₁ : 0 ≤ (u - 1) ^ 2 + v ^ 2 := by
    have := sq_nonneg (a := u - 1)
    have := sq_nonneg (a := v)
    grind
  have := mul_le_mul_of_nonneg_right h₀ h₁
  have := sq_nonneg (a := a - b)
  have := congrArg (fun t => (a * (a - b)) * t) hunit
  grind

theorem square_diff (x y : R) : (x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  have := sq_nonneg (a := x + y)
  grind

/-- G is the squared phase gap. V and E are nonnegative upper bounds for
the observed and residual squared moduli. On E₀ the leading terms may
have unequal amplitudes. -/
def Rotated (c G V E : R) : Prop :=
  (G = 0 ∧ 0 ≤ V ∧ 0 ≤ E) ∨
  ∃ a b u v x y r s : R, c ≤ a ∧ c ≤ b ∧ u ^ 2 + v ^ 2 = 1 ∧
    G = (u - 1) ^ 2 + v ^ 2 ∧ x - r = a * u - b ∧ y - s = a * v ∧
    x ^ 2 + y ^ 2 ≤ V ∧ r ^ 2 + s ^ 2 ≤ E

theorem phase_pointwise {c G V E : R} (hc : 0 ≤ c) (h : Rotated c G V E) :
    c ^ 2 * G ≤ 2 * (V + E) := by
  rcases h with ⟨rfl, hv, he⟩ | ⟨a, b, u, v, x, y, r, s, ha, hb, hu, hG, hx, hy, hv, he⟩
  · grind
  · have hh := normalize hc ha hb hu
    rw [← hG, ← hx, ← hy] at hh
    have := square_diff x r
    have := square_diff y s
    grind

variable {T : Type v}

/-- The minimal integral laws on the class P of integrable densities.
A describes the integration region. No value off that region is used. -/
structure Integration (A : T → Prop) (P : (T → R) → Prop) (I : (T → R) → R) : Prop where
  add_mem : ∀ {f g}, P f → P g → P (fun t => f t + g t)
  scale_mem : ∀ {f}, P f → ∀ c, P (fun t => c * f t)
  mono : ∀ {f g}, P f → P g → (∀ t, A t → f t ≤ g t) → I f ≤ I g
  add : ∀ {f g}, P f → P g → I (fun t => f t + g t) = I f + I g
  scale : ∀ {f}, P f → ∀ c, I (fun t => c * f t) = c * I f

/-- With r = 1/k, the transferred observation bound has size C(η+r)
and the lower-order terms have size Cr. After squaring, the result
retains the lower amplitude c as an explicit factor. -/
theorem phase_energy {A : T → Prop} {P : (T → R) → Prop} {I : (T → R) → R}
    (L : Integration A P I) {c C η r : R} {G V E : T → R}
    (hc : 0 ≤ c) (hη : 0 ≤ η) (hr : 0 ≤ r) (hg : P G) (hv : P V) (he : P E)
    (h : ∀ t, A t → Rotated c (G t) (V t) (E t))
    (hV : I V ≤ (C * (η + r)) ^ 2) (hE : I E ≤ (C * r) ^ 2) :
    c ^ 2 * I G ≤ (2 * C * (η + r)) ^ 2 := by
  have h₀ := L.mono (L.scale_mem hg (c ^ 2)) (L.scale_mem (L.add_mem hv he) 2)
    (fun t ht => phase_pointwise hc (h t ht))
  rw [L.scale hg, L.scale (L.add_mem hv he), L.add hv he] at h₀
  have h₁ : r ^ 2 ≤ (η + r) ^ 2 := by
    have := sq_nonneg (a := η)
    have := mul_nonneg hη hr
    grind
  have := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (a := C))
  grind

#print axioms normalize
#print axioms square_diff
#print axioms phase_pointwise
#print axioms phase_energy
end Helmholtz.Simple.Phase
