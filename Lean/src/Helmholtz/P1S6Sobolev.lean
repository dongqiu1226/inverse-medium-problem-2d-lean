import Helmholtz.P1S6Rapid

/-! Section 6. Pointwise control via a weighted one-dimensional Sobolev inequality. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

theorem real_sobolev {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (a y : ℝ) :
    a*f y^2 ≤ a^2*pair f f + pair (deriv f) (deriv f) := by
  let g := fun x => a * (f x * f x)
  have hs : ContDiff ℝ ∞ g := contDiff_const.mul (hf.mul hf)
  have hg : HasCompactSupport g := hc.mul_left.mul_left
  have hh := (derivative_smooth hs).continuous.integrable_of_hasCompactSupport
    (μ:=volume) hg.deriv
  have h := Decays.of_compact hf hc
  have hd := Decays.of_compact (derivative_smooth hf) hc.deriv
  have hi := (h.mul h).integrable.const_mul (a^2)
  have hj := (hd.mul hd).integrable
  have ht : Integrable (fun x => a^2*(f x*f x)+deriv f x*deriv f x) := hi.add hj
  have he : a*f y^2 = ∫ x in Iic y, deriv g x := by
    rw [hg.integral_Iic_deriv_eq (hs.of_le (by simp))]
    simp [g,sq]
  rw [he,pair,pair,← integral_const_mul,← integral_add hi hj]
  refine le_trans (b:=∫ x in Iic y, a^2*(f x*f x)+deriv f x*deriv f x)
    (integral_mono hh.integrableOn ht.integrableOn (fun x => ?_))
    (setIntegral_le_integral ht (Eventually.of_forall (fun x =>
      add_nonneg (mul_nonneg (sq_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _))))
  have hh' := (hf.differentiable (by simp) x).hasDerivAt
  have hdx : deriv g x = a * (deriv f x * f x + f x * deriv f x) :=
    ((hh'.mul hh').const_mul a).deriv
  rw [hdx]
  nlinarith [sq_nonneg (a*f x-deriv f x)]

theorem Test.sobolev {u : ℝ → ℂ} (hu : Test u) (a y : ℝ) :
    a*‖u y‖^2 ≤ a^2*mass u + mass (deriv u) := by
  have hℓ (ℓ : ℂ →L[ℝ] ℝ) : a*(ℓ (u y))^2 ≤ a^2*pair (ℓ ∘ u) (ℓ ∘ u) +
      pair (ℓ ∘ deriv u) (ℓ ∘ deriv u) := by
    rw [← hu.d_comp ℓ]
    exact real_sobolev (ℓ.contDiff.comp hu.smooth) (hu.compact.comp_left (map_zero ℓ)) a y
  have hh := add_le_add (hℓ Complex.reCLM) (hℓ Complex.imCLM)
  simp only [show ⇑Complex.reCLM = Complex.re by rfl,
    show ⇑Complex.imCLM = Complex.im by rfl] at hh
  rw [hu.mass_split,hu.d.mass_split,Complex.sq_norm,Complex.normSq_apply]
  linarith

theorem pointwise_rapid {ι : Type*} {k : ι → ℝ} {w : ι → ℝ → ℂ} {d : ℕ}
    (hk : ∀ i, 1 ≤ k i) (hw : ∀ i, Test (w i))
    (hu : Rapid k (fun i => mass (w i))) (hd : Growth k d (fun i => mass (deriv (w i))))
    (y : ι → ℝ) : Rapid k (fun i => ‖w i (y i)‖) := by
  apply Rapid.of_square (fun _ => norm_nonneg _) hk
  apply Rapid.from_iterations (d:=d) hk (X:=k) (fun _ => le_rfl) (fun _ => sq_nonneg _)
  intro n
  have ht := (hu ((n+d)*2)).raise hk (Nat.zero_le d)
  have hb := ht.add hd
  apply hb.mono (fun i => mul_nonneg (pow_nonneg (by linarith [hk i]) _) (sq_nonneg _))
  intro i
  have hh := (hw i).sobolev (k i^(n+d)) (y i)
  rw [pow_mul]
  have hx := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (hk i) (Nat.le_add_right n d)) (sq_nonneg ‖w i (y i)‖)
  exact hx.trans hh

#print axioms real_sobolev
#print axioms Test.sobolev
#print axioms pointwise_rapid
end Helmholtz.Instability.P1Strip
