import Helmholtz.WaveWindow

/-!
Energy variation for Lemma 3.1, manuscript lines 594–606.
The regularized proof permits zeros of the energy. The curve estimate
uses only the original interval, including unrestricted endpoint values.
-/
noncomputable section
namespace Helmholtz.WaveWindow

open MeasureTheory Set Filter
open scoped Topology

/-- One-dimensional Cauchy–Schwarz using a signed difference. -/
-- Paper Lemma 3.1, lines 573–623. Classification C (proof for this application).
theorem increment {a b T Y : ℝ} (hab : a ≤ b) (ht : 0 < T) (hlen : b-a ≤ T)
    {f g v : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hv : ContinuousOn v (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt v (g x) x)
    (bound : ∀ x ∈ Icc a b, (g x)^2 ≤ (f x)^2)
    (mass : (∫ x in a..b, f x ^ 2) ≤ Y^2) :
    (v b - v a)^2 ≤ T*Y^2 := by
  let D := v b - v a
  have hi := hg.intervalIntegrable_of_Icc (μ := volume) hab
  have hF := (hf.pow 2).intervalIntegrable_of_Icc (μ := volume) hab
  have hFt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hv hd hi
  have h₁ : IntervalIntegrable (fun x => 2*T*D*g x) volume a b :=
    hi.const_mul _
  have h₂ : IntervalIntegrable (fun x => T^2*f x^2) volume a b :=
    hF.const_mul _
  have h : (∫ x in a..b, 2*T*D*g x) ≤ ∫ x in a..b, T^2 * f x^2 + D^2 := by
    refine intervalIntegral.integral_mono_on hab h₁ (h₂.add intervalIntegrable_const) ?_
    intro x hx
    exact young_integrand T D (bound x hx)
  rw [intervalIntegral.integral_add h₂ intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, hFt] at h
  exact signed_increment ht hlen mass h

/-- Work with sqrt(E² + ε) and pass to the limit at zero from the right. -/
-- Paper Lemma 3.1, lines 573–623. Classification C (proof for this application).
theorem variation_sq {T Y : ℝ} (ht : 0 < T) (E F q : ℝ → ℝ)
    (hc : ContinuousOn E (Icc (-T) 0)) (hf : ContinuousOn F (Icc (-T) 0))
    (hq : ContinuousOn q (Icc (-T) 0)) (he : ∀ t ∈ Icc (-T) 0, 0 ≤ E t)
    (balance : ∀ t ∈ Ioo (-T) 0, HasDerivAt (fun s => E s ^ 2) (2*q t) t)
    (work : ∀ t ∈ Icc (-T) 0, |q t| ≤ E t * F t)
    (mass : (∫ x in (-T)..0, F x ^ 2) ≤ Y^2) (t : ℝ) (h : t ∈ Icc (-T) 0) :
    (E 0 - E t)^2 ≤ T*Y^2 := by
  have hsub : Icc t 0 ⊆ Icc (-T) 0 := fun _ hx => ⟨h.1.trans hx.1, hx.2⟩
  have hmass : (∫ x in t..0, F x ^ 2) ≤ Y^2 := by
    have h₁ : Icc (-T) t ⊆ Icc (-T) 0 := fun _ hx => ⟨hx.1, hx.2.trans h.2⟩
    have hs : ContinuousOn (fun x => F x ^ 2) (Icc (-T) 0) := hf.pow 2
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hs.mono h₁).intervalIntegrable_of_Icc h.1)
      ((hs.mono hsub).intervalIntegrable_of_Icc h.2)] at mass
    exact (le_add_of_nonneg_left (intervalIntegral.integral_nonneg_of_forall h.1
      (fun x => sq_nonneg (F x)))).trans mass
  let S := fun (ε x : ℝ) => Real.sqrt ((E x)^2 + ε)
  have hε (ε : ℝ) (hpos : 0 < ε) : (S ε 0 - S ε t)^2 ≤ T*Y^2 := by
    have hp (x : ℝ) : 0 < S ε x := Real.sqrt_pos.mpr (by positivity)
    have hsc : ContinuousOn (S ε) (Icc t 0) :=
      (((hc.mono hsub).pow 2).add continuousOn_const).sqrt
    let g := fun x => q x / S ε x
    have hgc : ContinuousOn g (Icc t 0) :=
      (hq.mono hsub).div hsc (fun x _ => (hp x).ne')
    refine increment h.2 ht (by linarith [h.1]) (hf.mono hsub) hgc hsc ?_ ?_ hmass
    · intro x hx
      have hd := balance x ⟨h.1.trans_lt hx.1, hx.2⟩
      have hw := (hd.add_const ε).sqrt (by
        change (E x)^2 + ε ≠ 0
        positivity)
      have hratio : 2*q x / (2*S ε x) = g x := by
        unfold g
        exact mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)
      rw [← hratio]
      exact hw
    · intro x hx
      have hq₂ : q x ^ 2 ≤ E x ^ 2 * F x ^ 2 := by
        simpa only [sq_abs, mul_pow] using
          pow_le_pow_left₀ (abs_nonneg _) (work x (hsub hx)) 2
      unfold g
      rw [div_pow, div_le_iff₀ (pow_pos (hp x) 2)]
      unfold S
      rw [Real.sq_sqrt (by positivity)]
      linarith only [hq₂, mul_nonneg hpos.le (sq_nonneg (F x))]
  have hzero : (0 : ℝ) ∈ Icc (-T) 0 := ⟨neg_nonpos.mpr ht.le, le_rfl⟩
  have hct : Continuous (fun ε => (S ε 0 - S ε t)^2) := by unfold S; fun_prop
  have hlim : (S 0 0 - S 0 t)^2 ≤ T*Y^2 := by
    apply le_of_tendsto (hct.continuousWithinAt
      (s := Ioi (0 : ℝ)) (x := 0))
    filter_upwards [self_mem_nhdsWithin] with ε hε'
    exact hε ε hε'
  simpa only [S, add_zero, Real.sqrt_sq (he 0 hzero), Real.sqrt_sq (he t h)] using hlim

/-! Kinetic plus potential energy. The complex Hilbert spaces can be
viewed as real ones here, taking real parts of the inner products. -/
section Test

variable {X G : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]

def energy (v : ℝ → X) (p : ℝ → G) (t : ℝ) :=
  Real.sqrt (‖v t‖^2 + ‖p t‖^2)

-- Paper Lemma 3.1, lines 573–623. Classification C (proof for this application).
theorem energy_sq (v : ℝ → X) (p : ℝ → G) (t : ℝ) :
    energy v p t ^ 2 = ‖v t‖^2 + ‖p t‖^2 :=
  Real.sq_sqrt (by positivity)

/-- v = ∂ₜφ, p = ∇φ, F = ∂ₜ²φ + Pφ. Green's identity cancels the
two spatial terms in the derivative of the squared energy. -/
-- Paper Lemma 3.1, lines 573–623. Classification C (proof for this application).
theorem energy_variation {T Y : ℝ} (ht : 0 < T) (hY : 0 ≤ Y)
    (v v' F : ℝ → X) (p p' : ℝ → G)
    (hv : ContinuousOn v (Icc (-T) 0)) (hp : ContinuousOn p (Icc (-T) 0))
    (hf : ContinuousOn F (Icc (-T) 0))
    (dv : ∀ t ∈ Ioo (-T) 0, HasDerivAt v (v' t) t)
    (dp : ∀ t ∈ Ioo (-T) 0, HasDerivAt p (p' t) t)
    (green : ∀ t ∈ Ioo (-T) 0, inner ℝ (p t) (p' t) =
      inner ℝ (v t) (F t - v' t))
    (mass : (∫ x in (-T)..0, ‖F x‖ ^ 2) ≤ Y^2) :
    ∀ t ∈ Icc (-T) 0, |energy v p t - energy v p 0| ≤ Real.sqrt T * Y := by
  let q := fun t => inner ℝ (v t) (F t)
  have hq : ContinuousOn q (Icc (-T) 0) := hv.inner (𝕜 := ℝ) hf
  have he : ContinuousOn (energy v p) (Icc (-T) 0) :=
    ((hv.norm.pow 2).add (hp.norm.pow 2)).sqrt
  have hder (t : ℝ) (hs : t ∈ Ioo (-T) 0) :
      HasDerivAt (fun s => energy v p s ^ 2) (2*q t) t := by
    have h := (dv t hs).norm_sq.add (dp t hs).norm_sq
    rw [green t hs, inner_sub_right, show
      2 * inner ℝ (v t) (v' t) + 2 * (inner ℝ (v t) (F t) - inner ℝ (v t) (v' t))
        = 2 * q t by unfold q; ring] at h
    simp_rw [energy_sq]
    exact h
  have hw (t : ℝ) (_ : t ∈ Icc (-T) 0) : |q t| ≤ energy v p t * ‖F t‖ := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  intro t h
  have hsq := variation_sq ht (energy v p) (fun x => ‖F x‖) q he hf.norm hq
    (fun _ _ => Real.sqrt_nonneg _) hder hw mass t h
  rw [abs_sub_comm]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt ht.le]
  exact hsq

#print axioms increment
#print axioms variation_sq
#print axioms energy_sq
#print axioms energy_variation

end Test
end Helmholtz.WaveWindow
end
