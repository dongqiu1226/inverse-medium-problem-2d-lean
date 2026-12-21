import P1S5Pole

/-!
Class C. Lemma 5.9, source/main.tex 3072–3081.
A term of the real chain rule contains d inverse powers of h, a powers
of secant, b powers of tangent, and an n-th differential of G.
-/
noncomputable section
namespace Helmholtz.P1S5Cone
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair Real Set
open scoped Topology
set_option maxHeartbeats 1650000

def radial (h : ℝ) (d a b : ℕ) (θ : ℝ) :=
  h⁻¹^d*secant θ^a*tan θ^b

def mono (G : Plane → ℂ) (h : ℝ) (z : Plane) {n : ℕ} (v : Fin n → Plane)
    (d a b : ℕ) (θ : ℝ) :=
  if cos θ = 0 then (0:ℂ) else radial h d a b θ • test G v (graph h z θ)

variable {h θ B : ℝ} {z : Plane} {n a b d s D : ℕ} {G : Plane → ℂ}
    {v : Fin n → Plane}

theorem radial_bound (hh : h ∈ Ioc 0 1) (hs : d ≤ s) (he : a+b ≤ 1+2*s)
    (hc : cos θ ≠ 0) (z : Plane) :
    |radial h d a b θ| ≤ h⁻¹^s * W h z θ^(1+2*s) := by
  obtain ⟨hw,hc',ht⟩ := W_bounds hh hc z
  have hp := hh.1
  have hm : 1 ≤ h⁻¹ := (one_le_inv₀ hp).mpr hh.2
  rw [radial,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow,abs_of_pos (inv_pos.mpr hp),mul_assoc]
  refine mul_le_mul (pow_le_pow_right₀ hm hs) ?_ (by positivity) (by positivity)
  refine le_trans ?_ (pow_le_pow_right₀ hw he)
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hc' _)
    (pow_le_pow_left₀ (abs_nonneg _) ht _) (by positivity) (by positivity)

theorem mono_bound (hG : Radius G D B) (hh : h ∈ Ioc 0 1)
    (hn : n ≤ D) (hs : d ≤ s) (he : a+b ≤ 1+2*s)
    (hv : ∀ i, ‖v i‖ ≤ 2) (z : Plane) (θ : ℝ) :
    ‖mono G h z v d a b θ‖ ≤ B*2^n*h⁻¹^s*decay s D h z θ := by
  by_cases hc : cos θ = 0
  · simp [mono,decay,hc]
  have hp := hh.1
  have hw : 0 < W h z θ := zero_lt_one.trans_le (W_bounds hh hc z).1
  have ht := radius_bound hG hn hv (graph h z θ)
  rw [W_eq hp] at ht
  rw [mono,if_neg hc,norm_smul,Real.norm_eq_abs,decay,if_neg hc]
  refine (mul_le_mul (radial_bound hh hs he hc z) ht (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem radial_deriv (hc : cos θ ≠ 0) (h : ℝ) (d a b : ℕ) :
    HasDerivAt (radial h d a b)
      ((a:ℝ)*radial h d a (b+1) θ + (b:ℝ)*radial h d (a+2) (b-1) θ) θ := by
  have ht := (((secant_hasDerivAt hc).pow a).const_mul (h⁻¹^d)).mul
    ((tan_hasDerivAt hc).pow b)
  have he :
      ((a:ℝ)*radial h d a (b+1) θ + (b:ℝ)*radial h d (a+2) (b-1) θ) =
      h⁻¹^d*((a:ℝ)*secant θ^(a-1)*(secant θ*tan θ))*tan θ^b +
        h⁻¹^d*secant θ^a*((b:ℝ)*tan θ^(b-1)*secant θ^2) := by
    unfold radial
    cases a with
    | zero => simp <;> ring
    | succ a =>
      simp only [Nat.succ_sub_one]
      ring
  rw [he]
  exact ht

theorem radial_shift (h θ : ℝ) (d a b : ℕ) :
    radial h d a b θ * (h⁻¹*secant θ^2) = radial h (d+1) (a+2) b θ := by
  unfold radial
  ring

#print axioms radial_bound
#print axioms mono_bound
#print axioms radial_deriv
#print axioms radial_shift
end Helmholtz.P1S5Cone
end
