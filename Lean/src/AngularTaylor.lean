import AngularMoments

/-!
Lemma 5.8, real-variable Taylor estimate for the unimodular plane wave
and moment cancellation against the actual annular perturbation.
Classification C.
-/

noncomputable section
namespace Helmholtz.Concentration.Angular
open Helmholtz.Concentration.Lines MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def exponent (s : ℝ) : ℂ := -Complex.I * (s : ℂ)
def power (j : ℕ) (s : ℝ) : ℂ := (exponent s)^j / (j.factorial : ℂ)
def trunc (N : ℕ) (s : ℝ) : ℂ := ∑ j ∈ Finset.range N, power j s
def residual (N : ℕ) (s : ℝ) : ℂ := wave s - trunc N s

theorem exponent_diff (s : ℝ) : HasDerivAt exponent (-Complex.I) s := by
  unfold exponent
  simpa [Complex.real_smul,mul_comm] using
    (hasDerivAt_id' s).smul_const (-Complex.I)

theorem power_succ_diff (n : ℕ) (s : ℝ) :
    HasDerivAt (power (n+1)) (-Complex.I * power n s) s := by
  have h := ((exponent_diff s).pow (n+1)).div_const (((n+1).factorial : ℕ) : ℂ)
  unfold power
  convert! h using 1
  have h₁ : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h₂ : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
  field_simp
  <;> ring

theorem trunc_succ (n : ℕ) (s : ℝ) : trunc (n+1) s = trunc n s + power n s :=
  Finset.sum_range_succ _ _

theorem trunc_zero_at (n : ℕ) : trunc (n+1) 0 = 1 := by
  induction n with
  | zero => simp [trunc,power]
  | succ n ih => rw [trunc_succ,ih]; simp [power,exponent]

theorem trunc_diff (n : ℕ) (s : ℝ) :
    HasDerivAt (trunc (n+1)) (-Complex.I * trunc n s) s := by
  induction n with
  | zero =>
    have he : trunc 1 = fun _ => (1:ℂ) := by funext t; simp [trunc,power]
    rw [he]
    simpa [trunc] using hasDerivAt_const s (1:ℂ)
  | succ n ih =>
    have he : trunc (n+1+1) = fun t => trunc (n+1) t + power (n+1) t :=
      funext (trunc_succ (n+1))
    rw [he,trunc_succ n s,mul_add]
    exact ih.add (power_succ_diff n s)

theorem residual_diff (n : ℕ) (s : ℝ) :
    HasDerivAt (residual (n+1)) (-Complex.I * residual n s) s := by
  have he : HasDerivAt wave (-Complex.I * wave s) s := by
    have h := ((Complex.hasDerivAt_exp (exponent s)).hasFDerivAt.restrictScalars ℝ)
      |>.comp_hasDerivAt s (exponent_diff s)
    unfold wave
    simpa [exponent,Function.comp_def,mul_comm] using h
  unfold residual
  rw [mul_sub]
  exact he.sub (trunc_diff n s)

theorem residual_cont (n : ℕ) : Continuous (residual n) := by
  cases n with
  | zero =>
    have he : residual 0 = wave := by funext t; simp [residual,trunc]
    rw [he]
    unfold wave
    fun_prop
  | succ n =>
    exact continuous_iff_continuousAt.mpr fun s => (residual_diff n s).continuousAt

/-- No exponential loss in |s|. The integration parameter varies over
[0,t] while s may have either sign. -/
theorem residual_scaled (n : ℕ) (s : ℝ) :
    ∀ t : ℝ, 0 ≤ t → ‖residual n (t*s)‖ ≤ t^n * |s|^n / (n.factorial : ℝ) := by
  induction n with
  | zero =>
    intro t _
    simp [residual,trunc,wave,Complex.norm_exp]
  | succ n ih =>
    intro t ht
    let G := fun u : ℝ => s • (-Complex.I * residual n (u*s))
    let H := fun u : ℝ => residual (n+1) (u*s)
    let A := |s|^(n+1)/(n.factorial : ℝ)
    have hG : Continuous G := by
      have hc := residual_cont n
      unfold G
      fun_prop
    have hH : Continuous H :=
      (residual_cont (n+1)).comp (continuous_id.mul continuous_const)
    have hd (u : ℝ) : HasDerivAt H (G u) u := by
      simpa [G,H,Function.comp_def] using (residual_diff n (u*s)).scomp u
        ((hasDerivAt_id' u).mul_const s)
    have he : (∫ u in (0:ℝ)..t, G u) = H t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hH.continuousOn
        (fun u _ => hd u) (hG.intervalIntegrable _ _)]
      simp [H,residual,trunc_zero_at,wave]
    have hm (u : ℝ) (hu : u ∈ Icc (0:ℝ) t) : ‖G u‖ ≤ u^n * A := by
      rw [show G u = s • (-Complex.I * residual n (u*s)) from rfl,
        norm_smul,Real.norm_eq_abs,norm_mul,norm_neg,Complex.norm_I,one_mul]
      refine (mul_le_mul_of_nonneg_left (ih u hu.1) (abs_nonneg s)).trans_eq ?_
      unfold A
      rw [pow_succ]
      ring
    change ‖H t‖ ≤ _
    rw [← he]
    calc
      _ ≤ ∫ u in (0:ℝ)..t, ‖G u‖ := by
        simp only [intervalIntegral.integral_of_le ht]
        exact norm_integral_le_integral_norm _
      _ ≤ ∫ u in (0:ℝ)..t, u^n * A :=
        intervalIntegral.integral_mono_on ht (hG.norm.intervalIntegrable _ _)
          (((continuous_id.pow n).mul continuous_const).intervalIntegrable _ _) hm
      _ = _ := by
        rw [intervalIntegral.integral_mul_const,integral_pow]
        unfold A
        simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ,Nat.cast_mul,
          Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_inv_rev]
        ring

theorem residual_bound (N : ℕ) (s : ℝ) :
    ‖residual N s‖ ≤ |s|^N / (N.factorial : ℝ) := by
  simpa using residual_scaled N s 1 zero_le_one

/-- Integrability and exact vanishing before subtracting the Taylor
polynomial from the Fourier integral. -/
theorem trunc_cancels (N : ℕ) (ξ : Plane) :
    ∀ n ≤ N,
      Integrable (fun z : Plane => trunc n (inner ℝ z ξ) * (mode N z : ℂ)) volume ∧
      (∫ z : Plane, trunc n (inner ℝ z ξ) * (mode N z : ℂ)) = 0 := by
  intro n hn
  induction n with
  | zero => simp [trunc]
  | succ n ih =>
    obtain ⟨hi,hz⟩ := ih (Nat.le_of_succ_le hn)
    let f := fun z : Plane => power n (inner ℝ z ξ) * (mode N z : ℂ)
    have hc : Continuous f := by
      have hh := (mode_smooth N).continuous
      simp only [f,power,exponent,div_eq_mul_inv]
      fun_prop
    have hf : Integrable f volume := hc.integrable_of_hasCompactSupport
      (compact_of_off fun z h => by simp [f,mode_zero N (Or.inr h)])
    have he : (∫ z : Plane, f z) = 0 := by
      let c := (-Complex.I)^n / (n.factorial : ℂ)
      calc
        _ = ∫ z : Plane, c * ((inner ℝ z ξ : ℂ)^n * (mode N z : ℂ)) := by
          apply integral_congr_ae
          filter_upwards with z
          unfold f c power exponent
          rw [mul_pow]
          ring
        _ = 0 := by
          rw [integral_const_mul,phase_moment_complex (show n < N from hn),mul_zero]
    have hsplit : (fun z : Plane => trunc (n+1) (inner ℝ z ξ) * (mode N z : ℂ)) =
        fun z => trunc n (inner ℝ z ξ) * (mode N z : ℂ) + f z := by
      funext z
      rw [trunc_succ,add_mul]
    rw [hsplit]
    exact ⟨hi.add hf, by rw [integral_add hi hf,hz,he,add_zero]⟩

#print axioms exponent_diff
#print axioms power_succ_diff
#print axioms trunc_succ
#print axioms trunc_zero_at
#print axioms trunc_diff
#print axioms residual_diff
#print axioms residual_cont
#print axioms residual_scaled
#print axioms residual_bound
#print axioms trunc_cancels
end Helmholtz.Concentration.Angular
end
