import Helmholtz.P1Short

/-! Lemma 4.4, 1014–1034, C. Duhamel estimate in interaction
coordinates, stability under spectral averaging, and integration of
the two-factor freezing error. No differentiability in operator norm
is required. -/
noncomputable section
open MeasureTheory Helmholtz.Nontrapping Helmholtz.P1Short Metric
namespace Helmholtz.P1Freeze

/-- On [0,s] or [s,0] the interaction-picture derivative is controlled
by the generator difference on the free orbit. This estimate is used
in the rescaled graph norm. -/
theorem duhamel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ℝ → E) (hw : Differentiable ℝ w) {A h : ℝ} (ha : 0 ≤ A) (hh : 0 ≤ h)
    (hd : ∀ t, ‖deriv w t‖ ≤ A*h*(1+‖t‖)) (s : ℝ) :
    ‖w s - w 0‖ ≤ A*h*(1+‖s‖)^2 := by
  have hb (t : ℝ) (ht : t ∈ closedBall (0:ℝ) ‖s‖) :
      ‖deriv w t‖ ≤ A*h*(1+‖s‖) := by
    rw [mem_closedBall,dist_zero_right] at ht
    exact (hd t).trans (mul_le_mul_of_nonneg_left (add_le_add_right ht _) (by positivity))
  have hs : s ∈ closedBall (0:ℝ) ‖s‖ := by simp
  have H := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => hw t) hb
    (convex_closedBall 0 ‖s‖) (mem_closedBall_self (norm_nonneg _)) hs
  rw [sub_zero] at H
  rw [sq,← mul_assoc]
  exact H.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left one_pos.le) (by positivity))

def moment (b : ℝ → ℂ) := ∫ t, ‖b t‖ * (1+‖t‖)^2

def average (b u : ℝ → ℂ) (s : ℝ) := ∫ t, b t * u (s+t)

/-- Averaging either evolution with the Fourier transform of the same
spectral cutoff retains the quadratic bound. -/
theorem averaged (u v b : ℝ → ℂ) (s : ℝ) {A h : ℝ} (ha : 0 ≤ A) (hh : 0 ≤ h)
    (hb : Integrable (fun t => ‖b t‖ * (1+‖t‖)^2))
    (hu : Integrable (fun t => b t * u (s+t)))
    (hv : Integrable (fun t => b t * v (s+t)))
    (he : ∀ r, ‖u r - v r‖ ≤ A*h*(1+‖r‖)^2) :
    ‖average b u s - average b v s‖ ≤ A * moment b * h * (1+‖s‖)^2 := by
  unfold average moment
  rw [← integral_sub hu hv]
  have hm := hb.const_mul (A*h*(1+‖s‖)^2)
  refine (norm_integral_le_of_norm_le hm ?_).trans_eq ?_
  · filter_upwards with t
    rw [← mul_sub,norm_mul]
    have hadd : 1+‖s+t‖ ≤ (1+‖s‖)*(1+‖t‖) := by
      linarith only [norm_add_le s t,mul_nonneg (norm_nonneg s) (norm_nonneg t)]
    refine (mul_le_mul_of_nonneg_left (he (s+t)) (norm_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hadd 2) (by positivity : 0 ≤ A*h))
      (norm_nonneg _)).trans_eq ?_
    ring
  · rw [integral_const_mul]
    ring

/-- The cutoff c is evaluated at hs. For smooth c with c(0)=1,
the gradient gives ‖c-1‖ ≤ L h |s|. -/
theorem pair_point {u v u₀ v₀ c : ℂ} {A B h L : ℝ} (s : ℝ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hh : 0 ≤ h) (hl : 0 ≤ L)
    (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) (hu₀ : ‖u₀‖ ≤ B)
    (he : ‖u-u₀‖ ≤ A*h*(1+‖s‖)^2)
    (hf : ‖v-v₀‖ ≤ A*h*(1+‖s‖)^2)
    (hc : ‖c-1‖ ≤ L*h*‖s‖) :
    ‖c*(u*v)-u₀*v₀‖ ≤ (L*B^2 + 2*A*B)*h*(1+‖s‖)^2 := by
  have hi : c*(u*v)-u₀*v₀ = (c-1)*(u*v) + (u-u₀)*v + u₀*(v-v₀) := by ring
  have hs : ‖s‖ ≤ (1+‖s‖)^2 := by nlinarith [norm_nonneg s]
  have hc' := hc.trans (mul_le_mul_of_nonneg_left hs (mul_nonneg hl hh))
  rw [hi]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  simp only [norm_mul]
  refine (add_le_add (add_le_add
    (mul_le_mul hc' (mul_le_mul hu hv (norm_nonneg _) hb) (by positivity) (by positivity))
    (mul_le_mul he hv (norm_nonneg _) (by positivity)))
    (mul_le_mul hu₀ hf (norm_nonneg _) hb)).trans_eq ?_
  ring

/-- The two bounds now go through the exact rescaled Schur argument
for h^ν. There is no remaining operator norm premise. -/
theorem pair_gain (u v u₀ v₀ : Plane → Plane → ℝ → ℂ) (c : ℝ → ℂ)
    (K : Plane → Plane → ℂ) (f g : Signal) {h A B L D ν : ℝ} {N : ℕ}
    (hh : 0 < h) (ha : 0 < A) (hb : 0 < B) (hl : 0 ≤ L) (hd : 0 < D)
    (hν : 0 < ν) (hν' : ν < 1) (ho : 2*ν+5 ≤ N*(1-ν))
    (hm : Measurable (Function.uncurry K))
    (he : ∀ x y, K x y = ((h⁻¹^2:ℝ):ℂ) * ∫ s,
      c (h*s)*(u x y s*v x y s)-u₀ x y s*v₀ x y s)
    (hu : ∀ x y s, ‖u x y s‖ ≤ B) (hv : ∀ x y s, ‖v x y s‖ ≤ B)
    (hu₀ : ∀ x y s, ‖u₀ x y s‖ ≤ B)
    (hf : ∀ x y s, ‖u x y s-u₀ x y s‖ ≤ A*h*(1+‖s‖)^2)
    (hf' : ∀ x y s, ‖v x y s-v₀ x y s‖ ≤ A*h*(1+‖s‖)^2)
    (hc : ∀ s, ‖c (h*s)-1‖ ≤ L*h*‖s‖)
    (hr : ∀ x y s, ‖c (h*s)*(u x y s*v x y s)‖ ≤
      D * (1+‖s‖+‖h⁻¹ • (x-y)‖)^(-(N:ℝ)))
    (hr' : ∀ x y s, ‖u₀ x y s*v₀ x y s‖ ≤
      D * (1+‖s‖+‖h⁻¹ • (x-y)‖)^(-(N:ℝ)))
    (rep : ∀ᵐ x : Plane ∂volume, Integrable (fun y => K x y * f y) ∧
      g x = ∫ y, K x y * f y) :
    ‖g‖ ≤ ((L*B^2+2*A*B)^ν * (2*D)^(1-ν) * massT * massZ) * h^ν * ‖f‖ := by
  refine freezing_gain (fun x y s => c (h*s)*(u x y s*v x y s)-u₀ x y s*v₀ x y s)
    K f g hh (by positivity) (by positivity) hν hν' ho hm he ?_ ?_ rep
  · intro x y s
    exact pair_point s ha.le hb.le hh.le hl (hu x y s) (hv x y s) (hu₀ x y s)
      (hf x y s) (hf' x y s) (hc s)
  · intro x y s
    exact (norm_sub_le _ _).trans ((add_le_add (hr x y s) (hr' x y s)).trans_eq (by ring))

#print axioms duhamel
#print axioms averaged
#print axioms pair_point
#print axioms pair_gain
end Helmholtz.P1Freeze
end

