import HourAStatic

/-!
Lemma 4.7. Insert the actual oscillatory time kernels. The gain h³
in the fixed-time estimate pays the three inverse powers of h. The
factor h² in the projected correction is still available.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Causal
open MeasureTheory Filter Set
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (Kernel timeKernel timeIntegrand upperTime joint)
open Helmholtz.P1S4Integral (term Field)
open Helmholtz.P1S4Actual (Test)
open scoped Real ComplexConjugate

variable {X Y J : Kernel} {q v : Field} {T h D C Q S : ℝ} {ω : ℝ → ℝ}

def oscillation (h E : ℝ) (ω : ℝ → ℝ) (t : ℝ) :=
  Complex.exp (((t*E/h:ℝ):ℂ)*Complex.I) * (ω t:ℂ)

theorem oscillation_cont (h E : ℝ) (hω : Continuous ω) : Continuous (oscillation h E ω) := by
  unfold oscillation
  fun_prop

theorem oscillation_norm (h E : ℝ) (ω : ℝ → ℝ) (t : ℝ) :
    ‖oscillation h E ω t‖ = |ω t| := by
  rw [oscillation,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs]
  simp

def adjKernel (J : Kernel) : Kernel := fun t y z => conj (J t z y)

def middle (J : Kernel) (ω : ℝ → ℝ) (h E : ℝ) (z y : Plane) :=
  conj (upperTime h ω (adjKernel J) E y z)

theorem time_identity (hs : ∀ t ∉ times T, ω t = 0) (h E : ℝ)
    (X : Kernel) (x z : Plane) :
    timeKernel h ω X E x z = ((2*π*h:ℝ):ℂ)⁻¹ *
      ∫ t in times T, oscillation h E ω t * X t x z := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rfl
  · exact fun t ht => by simp [oscillation,hs _ ht]

theorem middle_identity (hs : ∀ t ∉ times T, ω t = 0) (h E : ℝ)
    (J : Kernel) (z y : Plane) :
    middle J ω h E z y = conj (Complex.I / (h:ℂ)) *
      ∫ t in future T, conj (oscillation h E ω t) * J t z y := by
  have he : (∫ t in Ioi (0:ℝ), timeIntegrand h ω (adjKernel J) E y z t) =
      ∫ t in future T, timeIntegrand h ω (adjKernel J) E y z t := by
    rw [future,inter_comm,← Measure.restrict_restrict (show MeasurableSet (times T) from measurableSet_Icc)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => by simp [timeIntegrand,hs t ht])).symm
  rw [middle,upperTime,he,map_mul,← integral_conj]
  apply congrArg (fun z => conj (Complex.I/(h:ℂ)) * z)
  apply integral_congr_ae
  filter_upwards with t
  change conj (oscillation h E ω t * conj (J t z y)) = _
  rw [map_mul,starRingEnd_self_apply]

def timeCost (T D C : ℝ) := volume.real (times T)^3 * D^3 * C

theorem timeCost_nn (T : ℝ) (hd : 0 ≤ D) (hc : 0 ≤ C) : 0 ≤ timeCost T D C := by
  unfold timeCost
  positivity

theorem clock_product (hh : 0 < h) :
    ‖((2*π*h:ℝ):ℂ)⁻¹ * ((2*π*h:ℝ):ℂ)⁻¹ * conj (Complex.I / (h:ℂ))‖ ≤ (h⁻¹)^3 := by
  rw [norm_mul,norm_mul,norm_inv,Complex.norm_of_nonneg (by positivity),
    Complex.norm_conj,norm_div,Complex.norm_I,Complex.norm_of_nonneg hh.le,one_div]
  have hs : (2*π*h)⁻¹ ≤ h⁻¹ :=
    one_div_le_one_div_of_le hh (le_mul_of_one_le_left hh.le (by linarith [Real.pi_gt_three] : 1 ≤ 2*π)) |>
      fun h => by simpa only [one_div] using h
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hs hs (by positivity) (by positivity))
    (inv_nonneg.mpr hh.le)).trans_eq (by ring)

theorem averaged (hh : 0 < h) (hc : 0 ≤ C) (hd : 0 ≤ D) (hQ : 0 ≤ Q) (hS : 0 ≤ S)
    (hω : Continuous ω) (hs : ∀ t ∉ times T, ω t = 0) (hd' : ∀ t ∈ times T, |ω t| ≤ D)
    (hx : joint X) (hy : joint Y) (hj : joint J) (hq : Test q) (hv : Test v)
    (hb : Instant T h C X J Y q v Q S) (x : Plane) (E : ℝ) :
    ‖term (timeKernel h ω X E x) (timeKernel h ω Y E x)
      (middle J ω h E) q v‖ ≤ timeCost T D C*Q*S := by
  let p := oscillation h E ω
  let L := fun t z => p t * X t x z
  let N := fun t y => p t * Y t x y
  let K := fun t z y => conj (p t) * J t z y
  have hp : Continuous p := oscillation_cont h E hω
  have hL : Continuous (Function.uncurry L) :=
    (hp.comp continuous_fst).mul (hx.comp
      (by fun_prop : Continuous (fun z : ℝ × Plane => (z.1,x,z.2))))
  have hN : Continuous (Function.uncurry N) :=
    (hp.comp continuous_fst).mul (hy.comp
      (by fun_prop : Continuous (fun z : ℝ × Plane => (z.1,x,z.2))))
  have hK : Continuous (fun u : ℝ × Plane × Plane => K u.1 u.2.1 u.2.2) :=
    (continuous_star.comp (hp.comp continuous_fst)).mul hj
  have hnorm (t : ℝ) (ht : t ∈ times T) : ‖p t‖ ≤ D :=
    (oscillation_norm h E ω t).trans_le (hd' _ ht)
  have bound (u : ℝ) (hu : u ∈ times T) (t : ℝ) (ht : t ∈ future T)
      (w : ℝ) (hw : w ∈ times T) :
      ‖term (L u) (N w) (K t) q v‖ ≤ D^3*(C*h^3*Q*S) := by
    have hprod : ‖p u * p w * conj (p t)‖ ≤ D^3 := by
      rw [norm_mul,norm_mul,Complex.norm_conj]
      exact (mul_le_mul (mul_le_mul (hnorm _ hu) (hnorm _ hw) (norm_nonneg _) hd)
        (hnorm _ ht.2) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    unfold L N K
    rw [scalar_term,norm_mul]
    exact mul_le_mul hprod (hb x _ hu _ ht _ hw) (norm_nonneg _) (by positivity)
  have he := average_three hL hN hK hq hv (by positivity : 0 ≤ D^3*(C*h^3*Q*S)) bound
  have h₁ (U : Kernel) : timeKernel h ω U E x =
      (fun z => ((2*π*h:ℝ):ℂ)⁻¹ * ∫ t in times T, p t * U t x z) :=
    funext (time_identity hs h E U x)
  have h₂ : middle J ω h E =
      (fun z y => conj (Complex.I/(h:ℂ)) * ∫ t in future T, K t z y) :=
    funext fun z => funext (middle_identity hs h E J z)
  rw [h₁ X,h₁ Y,h₂,scalar_term,norm_mul]
  refine (mul_le_mul (clock_product hh) he (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold timeCost
  field_simp <;> ring

end Helmholtz.Nontrapping.ShellGain.Causal
end
