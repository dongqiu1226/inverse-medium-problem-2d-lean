import OpticalWaveJet

/-!
Lemma 5.2. The local optical metric is ds² + j(s,θ)² dθ².
The angular first-order coefficient is -jθ / j³. The derivatives in the
operator and in both transport expressions are actual Lean derivatives.
Identifying the chart with the global optical geometry is a separate task.
-/
noncomputable section
namespace Helmholtz.Simple.OpticalWKB
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

abbrev Field := ℝ → ℝ → ℝ
abbrev CField := ℝ → ℝ → ℂ

def radial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ → ℝ → E) (s θ : ℝ) := deriv (fun t => a t θ) s

def angular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ → ℝ → E) (s θ : ℝ) := deriv (a s) θ

def Regular (a : Field) (s θ : ℝ) :=
  Jet (fun t => a t θ) s ∧ Jet (a s) θ

def jac (j : Field) (s θ : ℝ) := radial j s θ / j s θ
def invSq (j : Field) (s θ : ℝ) := 1 / (j s θ)^2
def drift (j : Field) (s θ : ℝ) := -(angular j s θ / (j s θ)^3)

def lap (j a : Field) (s θ : ℝ) :=
  radial (radial a) s θ + jac j s θ * radial a s θ +
    invSq j s θ * angular (angular a) s θ + drift j s θ * angular a s θ

def transport (j a : Field) (s θ : ℝ) :=
  2 * radial a s θ + jac j s θ * a s θ

def helmholtz (j : Field) (k : ℝ) (u : CField) (s θ : ℝ) :=
  radial (radial u) s θ + (jac j s θ : ℂ) * radial u s θ +
    (invSq j s θ : ℂ) * angular (angular u) s θ +
    (drift j s θ : ℂ) * angular u s θ + (k:ℂ)^2 * u s θ

def field (k : ℝ) (a b : Field) (s θ : ℝ) :=
  carrier k s * combine (Complex.I / (k:ℂ)) (a s θ) (b s θ)

theorem operator_expansion {a b : Field} {s θ : ℝ} (ha : Regular a s θ)
    (hb : Regular b s θ) (j : Field) {k : ℝ} (hk : k ≠ 0) :
    helmholtz j k (field k a b) s θ = carrier k s *
      ((lap j a s θ : ℂ) - (transport j b s θ : ℂ) +
       freq k * (transport j a s θ : ℂ) +
       (Complex.I / (k:ℂ)) * (lap j b s θ : ℂ)) := by
  let q := Complex.I / (k:ℂ)
  have hr := pack_jet (carrier_deriv k) q ha.1 hb.1
  have hθ : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => carrier k s) (carrier k s * 0) t := by
    intro t
    rw [mul_zero]
    exact hasDerivAt_const _ _
  have ht := pack_jet hθ q ha.2 hb.2
  have he : radial (field k a b) s θ = carrier k s *
      (freq k * combine q (a s θ) (b s θ) +
        combine q (radial a s θ) (radial b s θ)) := hr.1
  have he₂ : radial (radial (field k a b)) s θ = carrier k s *
      ((freq k)^2 * combine q (a s θ) (b s θ) +
        2*freq k * combine q (radial a s θ) (radial b s θ) +
        combine q (radial (radial a) s θ) (radial (radial b) s θ)) := hr.2
  have ht₁ : angular (field k a b) s θ = carrier k s *
      combine q (angular a s θ) (angular b s θ) := by
    simpa only [angular, field, pack, q, zero_mul,zero_add] using! ht.1
  have ht₂ : angular (angular (field k a b)) s θ = carrier k s *
      combine q (angular (angular a) s θ) (angular (angular b) s θ) := by
    simpa only [angular, field, pack, q, zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,zero_add] using! ht.2
  have h₁ : freq k ^ 2 = -(k:ℂ)^2 := by rw [freq,mul_pow,Complex.I_sq]; ring
  have h₂ : freq k * q = -1 := by
    unfold q freq
    have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk
    field_simp
    <;> simp [pow_two]
  rw [helmholtz,he₂,he,ht₂,ht₁,h₁]
  change _ + (k:ℂ)^2 * (carrier k s * combine q (a s θ) (b s θ)) = _
  unfold lap transport combine
  push_cast
  change _ = carrier k s * (_ - _ + freq k * _ + q * _)
  linear_combination carrier k s *
    (2*((radial b s θ : ℝ) : ℂ) + (jac j s θ : ℂ)*(b s θ : ℂ)) * h₂

theorem exact_error {a b j : Field} {s θ : ℝ}
    (ha : Regular a s θ) (hb : Regular b s θ)
    (h₀ : transport j a s θ = 0) (h₁ : transport j b s θ = lap j a s θ)
    {k : ℝ} (hk : k ≠ 0) :
    ‖helmholtz j k (field k a b) s θ‖ = |lap j b s θ| / |k| := by
  rw [operator_expansion ha hb j hk,h₀,h₁,Complex.ofReal_zero,mul_zero,sub_self,
    zero_add,zero_add,norm_mul,carrier_norm,one_mul,norm_mul,norm_div,
    Complex.norm_I,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  ring

#print axioms operator_expansion
#print axioms exact_error
end Helmholtz.Simple.OpticalWKB
end
