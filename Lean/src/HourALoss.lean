import HourATime

/-!
Stability of the spatial double integral under the single-leg errors.
All pointwise estimates are restricted to the supports of the two
multipliers. Each bounded leg costs h⁻³, so the error criterion h⁸
allows h⁻¹ for each low-pass multiplier in L¹.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Causal
open MeasureTheory Filter Set
open Helmholtz.P1S4Actual (Test)
open Helmholtz.P1S4Integral (Field Kernel term)
open Helmholtz.WFA3 (inner_int outer_int)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (joint timeKernel upperTime)
open scoped Real ComplexConjugate

variable {T h C A D Q S : ℝ} {ω : ℝ → ℝ}
    {q v L N L' N' : Field} {K K' : Kernel}

theorem time_cont (hω : Continuous ω) (hs : ∀ t ∉ times T, ω t = 0)
    {X : ℝ → Kernel} (hx : joint X) (h E : ℝ) (x : Plane) :
    Continuous (timeKernel h ω X E x) := by
  have he : timeKernel h ω X E x = fun z => ((2*π*h:ℝ):ℂ)⁻¹ *
      ∫ t in times T, oscillation h E ω t * X t x z :=
    funext (time_identity hs h E X x)
  rw [he]
  exact continuous_const.mul (average_cont
    (U := fun t z => oscillation h E ω t * X t x z)
    (((oscillation_cont h E hω).comp continuous_fst).mul (hx.comp
      (by fun_prop : Continuous (fun z : ℝ × Plane => (z.1,x,z.2))))) T)

theorem middle_cont (hω : Continuous ω) (hs : ∀ t ∉ times T, ω t = 0)
    {J : ℝ → Kernel} (hj : joint J) (h E : ℝ) :
    Continuous (Function.uncurry (middle J ω h E)) := by
  let p := oscillation h E ω
  let F := fun z : Plane × Plane => fun t => conj (p t)*J t z.1 z.2
  have hc : Continuous (Function.uncurry F) :=
    (continuous_star.comp ((oscillation_cont h E hω).comp continuous_snd)).mul
      (hj.comp (continuous_snd.prodMk continuous_fst))
  have he : Function.uncurry (middle J ω h E) =
      fun z => conj (Complex.I/(h:ℂ)) *
        ∫ t in times T, F z t ∂(volume.restrict (Ioi 0)) := by
    funext z
    change middle J ω h E z.1 z.2 = _
    rw [Measure.restrict_restrict (show MeasurableSet (times T) from measurableSet_Icc),inter_comm]
    exact middle_identity hs h E J z.1 z.2
  rw [he]
  exact continuous_const.mul (continuous_parametric_integral_of_continuous hc isCompact_Icc)

theorem triple_error {x y z u w j : ℂ} (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) (hw : ‖w‖ ≤ A) (hj : ‖j‖ ≤ A)
    (h₁ : ‖x-u‖ ≤ D) (h₂ : ‖y-w‖ ≤ D) (h₃ : ‖z-j‖ ≤ D) :
    ‖x*y*z-u*w*j‖ ≤ 3*A^2*D := by
  rw [show x*y*z-u*w*j = x*y*(z-j) + x*(y-w)*j + (x-u)*w*j by ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_mul]
  exact (add_le_add (add_le_add
    (mul_le_mul (mul_le_mul hx hy (norm_nonneg _) ha) h₃ (norm_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul hx h₂ (norm_nonneg _) ha) hj (norm_nonneg _) (by positivity)))
    (mul_le_mul (mul_le_mul h₁ hw (norm_nonneg _) hd) hj (norm_nonneg _) (by positivity))).trans_eq
      (by ring)

theorem term_difference (hq : Test q) (hv : Test v)
    (hl : Continuous L) (hn : Continuous N) (hk : Continuous (Function.uncurry K))
    (hl' : Continuous L') (hn' : Continuous N') (hk' : Continuous (Function.uncurry K'))
    (hd : 0 ≤ D)
    (diff : ∀ z y, q z ≠ 0 → v y ≠ 0 → ‖L z*N y*K z y-L' z*N' y*K' z y‖ ≤ D) :
    ‖term L N K q v - term L' N' K' q v‖ ≤
      (∫ y, ‖v y‖) * ((∫ z, ‖q z‖) * D) := by
  have hi : Integrable q volume := hq.cont.integrable_of_hasCompactSupport hq.compact
  have hj : Integrable v volume := hv.cont.integrable_of_hasCompactSupport hv.compact
  unfold term
  rw [← integral_sub (outer_int hl hn hk hq hv) (outer_int hl' hn' hk' hq hv),
    ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hj.norm.mul_const _) ?_
  filter_upwards with y
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul]
  have h₁ := ((inner_int hl hk hq y).const_mul (v y)).const_mul (N y)
  have h₂ := ((inner_int hl' hk' hq y).const_mul (v y)).const_mul (N' y)
  rw [← integral_sub h₁ h₂,← integral_mul_const,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hi.norm.mul_const D).const_mul ‖v y‖) ?_
  filter_upwards with z
  change ‖N y*(v y*(L z*(q z*K z y))) - N' y*(v y*(L' z*(q z*K' z y)))‖ ≤ _
  rw [show N y*(v y*(L z*(q z*K z y))) - N' y*(v y*(L' z*(q z*K' z y))) =
    v y*(q z*(L z*N y*K z y - L' z*N' y*K' z y)) by ring,norm_mul,norm_mul]
  by_cases hq' : q z = 0
  · simp [hq']
  by_cases hv' : v y = 0
  · simp [hv']
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (diff z y hq' hv') (norm_nonneg _)) (norm_nonneg _)

structure LegErrors (q v L N L' N' : Field) (K K' : Kernel) (h C : ℝ) : Prop where
  left : Continuous L
  right : Continuous N
  center : Continuous (Function.uncurry K)
  lsize : ∀ z, q z ≠ 0 → ‖L z‖ ≤ C*(h⁻¹)^3
  rsize : ∀ y, v y ≠ 0 → ‖N y‖ ≤ C*(h⁻¹)^3
  rsize' : ∀ y, v y ≠ 0 → ‖N' y‖ ≤ C*(h⁻¹)^3
  csize : ∀ z y, q z ≠ 0 → v y ≠ 0 → ‖K' z y‖ ≤ C*(h⁻¹)^3
  ldiff : ∀ z, q z ≠ 0 → ‖L z-L' z‖ ≤ C*h^8
  rdiff : ∀ y, v y ≠ 0 → ‖N y-N' y‖ ≤ C*h^8
  cdiff : ∀ z y, q z ≠ 0 → v y ≠ 0 → ‖K z y-K' z y‖ ≤ C*h^8

theorem LegErrors.bound (e : LegErrors q v L N L' N' K K' h C)
    (hh : 0 < h) (hc : 0 ≤ C) (ha : 0 ≤ A) (hQ : 0 ≤ Q) (hS : 0 ≤ S)
    (hq : Test q) (hv : Test v)
    (hq' : (∫ z, ‖q z‖) ≤ A*h⁻¹*Q) (hv' : (∫ y, ‖v y‖) ≤ A*h⁻¹*S)
    (hl' : Continuous L') (hn' : Continuous N') (hk' : Continuous (Function.uncurry K')) :
    ‖term L N K q v - term L' N' K' q v‖ ≤ 3*C^3*A^2*Q*S := by
  let K₀ := 3*(C*(h⁻¹)^3)^2*(C*h^8)
  have h₀ : 0 ≤ K₀ := by unfold K₀; positivity
  have hd (z y : Plane) (hz : q z ≠ 0) (hy : v y ≠ 0) :
      ‖L z*N y*K z y - L' z*N' y*K' z y‖ ≤ K₀ :=
    triple_error (by positivity) (by positivity) (e.lsize _ hz) (e.rsize _ hy)
      (e.rsize' _ hy) (e.csize _ _ hz hy) (e.ldiff _ hz) (e.rdiff _ hy) (e.cdiff _ _ hz hy)
  have hi : 0 ≤ ∫ z, ‖q z‖ := integral_nonneg (fun _ => norm_nonneg _)
  refine (term_difference hq hv e.left e.right e.center hl' hn' hk' h₀ hd).trans ?_
  refine (mul_le_mul hv' (mul_le_mul_of_nonneg_right hq' h₀)
    (by positivity) (by positivity)).trans_eq ?_
  unfold K₀
  field_simp <;> ring

end Helmholtz.Nontrapping.ShellGain.Causal
end
