import Helmholtz.P1S5AngularBound

/-!
Class C. Lemma 5.9, source/main.tex 3082–3103.
The sign projection commutes with angular differentiation. For the
derivative of a series use the summability established for the projected
derivative, without assuming a decay estimate on its Fourier tail.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open MeasureTheory AddCircle Real
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1300000

def term (f : ℝ → ℂ) (σ : Bool) (n : ℕ) (x : ℝ) :=
  coeff f (mode σ n) * fourier (mode σ n) (x : AddCircle (2*π))

def angular (f : ℝ → ℂ) (σ : Bool) (x : ℝ) := ∑' n, term f σ n x

theorem term_norm (f : ℝ → ℂ) (σ : Bool) (n : ℕ) (x : ℝ) :
    ‖term f σ n x‖ = ‖coeff f (mode σ n)‖ := by
  rw [term,norm_mul,fourier_apply,Circle.norm_coe,mul_one]

theorem term_deriv {f g : ℝ → ℂ} (hp : f (2*π) = f 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (σ : Bool) (n : ℕ) (x : ℝ) :
    HasDerivAt (term f σ n) (term g σ n x) x := by
  have hh := fourierCoeffOn_of_hasDerivAt period_pos (mode_ne σ n)
    (fun x _ => hd x) (hg.intervalIntegrable _ _)
  have he : coeff g (mode σ n) = Complex.I * (mode σ n:ℂ) * coeff f (mode σ n) := by
    unfold coeff
    rw [hh,hp,sub_self,mul_zero,zero_sub]
    push_cast
    have hn : (mode σ n:ℂ) ≠ 0 := by exact_mod_cast mode_ne σ n
    have hp' : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring
  have hz : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold term
  rw [he]
  convert (hasDerivAt_fourier (2*π) (mode σ n) x).const_mul (coeff f (mode σ n)) using 1
  <;> first | rfl | (push_cast; field_simp <;> ring)

theorem term_sum {f g : ℝ → ℂ} (hp : f (2*π) = f 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (σ : Bool) (x : ℝ) : Summable (fun n => ‖term f σ n x‖) := by
  simp_rw [term_norm]
  exact (angular_sum hp hd hg zero_lt_one σ).1

theorem angular_deriv {f g k : ℝ → ℂ} (hp : f (2*π) = f 0) (hp' : g (2*π) = g 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hd' : ∀ x, HasDerivAt g (k x) x)
    (hk : Continuous k) (σ : Bool) (x : ℝ) :
    HasDerivAt (angular f σ) (angular g σ x) x := by
  have hg := continuous_iff_continuousAt.mpr fun x => (hd' x).continuousAt
  exact hasDerivAt_tsum (angular_sum hp' hd' hk zero_lt_one σ).1
    (term_deriv hp hd hg σ) (fun n y => (term_norm g σ n y).le)
    (term_sum hp hd hg σ 0).of_norm x

theorem angular_bound {f g : ℝ → ℂ} (hp : f (2*π) = f 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    {h B : ℝ} (hh : 0 < h) (σ : Bool)
    (h₁ : ∀ x, ‖f x‖ ≤ B) (h₂ : ∀ x, h*‖g x‖ ≤ B) (x : ℝ) :
    ‖angular f σ x‖ ≤ 2*B / √h := by
  refine (norm_tsum_le_tsum_norm (term_sum hp hd hg σ x)).trans ?_
  simp_rw [term_norm]
  exact angular_loss hp hd hg hh σ h₁ h₂

#print axioms term_norm
#print axioms term_deriv
#print axioms term_sum
#print axioms angular_deriv
#print axioms angular_bound
end Helmholtz.P1S5Angular
end
