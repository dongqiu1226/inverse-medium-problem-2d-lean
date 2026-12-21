import AngularTaylor

/-!
Lemma 5.8, Fourier tail on a continuous frequency disk growing linearly
with angular order. Classification C. The wave and normalization are
exactly those of Lines.hat.
-/

noncomputable section
namespace Helmholtz.Concentration.Angular
open Helmholtz.Concentration.Lines MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def field (N : ℕ) (z : Plane) := (mode N z : ℂ)

def tail (N : ℕ) (ξ z : Plane) := residual N (inner ℝ z ξ) * field N z

theorem tail_integrable (N : ℕ) (ξ : Plane) : Integrable (tail N ξ) volume := by
  have hc := residual_cont N
  have hm := (mode_smooth N).continuous
  have ht : Continuous (tail N ξ) := by
    unfold tail field
    fun_prop
  exact ht.integrable_of_hasCompactSupport (compact_of_off fun z h => by
    simp [tail,field,mode_zero N (Or.inr h)])

theorem hat_eq_tail (N : ℕ) (ξ : Plane) :
    hat (field N) ξ = (((2*π : ℝ) : ℂ))⁻¹ * ∫ z : Plane, tail N ξ z := by
  obtain ⟨hi,hz⟩ := trunc_cancels N ξ N le_rfl
  unfold hat
  congr 1
  calc
    _ = ∫ z : Plane, tail N ξ z + trunc N (inner ℝ z ξ) * (mode N z : ℂ) := by
      apply integral_congr_ae
      filter_upwards with z
      unfold tail field residual wave
      ring
    _ = _ := by rw [integral_add (tail_integrable N ξ) hi,hz,add_zero]

def carrierDisk := closedBall (0:Plane) (1/4)

theorem tail_bound (N : ℕ) (ξ z : Plane) :
    ‖tail N ξ z‖ ≤ carrierDisk.indicator
      (fun _ => (‖ξ‖/4)^N / (N.factorial : ℝ)) z := by
  by_cases hz : z ∈ carrierDisk
  · rw [indicator_of_mem hz]
    rw [carrierDisk,mem_closedBall,dist_zero_right] at hz
    have hdot : |inner ℝ z ξ| ≤ ‖ξ‖/4 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      nlinarith only [mul_le_mul_of_nonneg_right hz (norm_nonneg ξ)]
    rw [tail,norm_mul,field,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mode_bound _ _)).trans
      ((residual_bound N _).trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) hdot N) (by positivity)))
  · rw [indicator_of_notMem hz]
    have h : 1/4 ≤ ‖z‖ := by
      simp only [carrierDisk,mem_closedBall,dist_zero_right,not_le] at hz
      exact hz.le
    simp [tail,field,mode_zero N (Or.inr h)]

def mass := ‖(((2*π : ℝ) : ℂ))⁻¹‖ * volume.real carrierDisk

theorem mass_nonneg : 0 ≤ mass :=
  mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg

theorem factorial_tail (N : ℕ) (ξ : Plane) :
    ‖hat (field N) ξ‖ ≤ mass * ((‖ξ‖/4)^N / (N.factorial : ℝ)) := by
  let B := (‖ξ‖/4)^N / (N.factorial : ℝ)
  have hm : MeasurableSet carrierDisk := measurableSet_closedBall
  have hi : Integrable (carrierDisk.indicator (fun _ => B)) volume :=
    (integrable_indicator_iff hm).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hb : ‖∫ z : Plane, tail N ξ z‖ ≤ volume.real carrierDisk * B := by
    calc
      _ ≤ ∫ z : Plane, ‖tail N ξ z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z : Plane, carrierDisk.indicator (fun _ => B) z :=
        integral_mono (tail_integrable N ξ).norm hi (tail_bound N ξ)
      _ = _ := by rw [integral_indicator_const _ hm,smul_eq_mul]
  rw [hat_eq_tail,norm_mul,mass,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

/-- Elementary factorial inequality n^n ≤ exp(1)^n n!. This proof
does not require an asymptotic form of Stirling's formula. -/
theorem elementary_factorial (N : ℕ) :
    (N:ℝ)^N ≤ Real.exp 1 ^ N * (N.factorial:ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      norm_num
      <;> linarith [Real.add_one_le_exp (1:ℝ)]
    have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hratio : ((n:ℝ)+1)^n ≤ (n:ℝ)^n * Real.exp 1 := by
      have h : (1+(n:ℝ)⁻¹)^n ≤ Real.exp 1 := by
        have hx : 1+(n:ℝ)⁻¹ ≤ Real.exp (n:ℝ)⁻¹ := by
          linarith [Real.add_one_le_exp ((n:ℝ)⁻¹)]
        have hp := pow_le_pow_left₀ (by positivity) hx n
        rwa [← Real.exp_nat_mul,mul_inv_cancel₀ hn'.ne'] at hp
      calc
        _ = ((n:ℝ) * (1+(n:ℝ)⁻¹))^n := by
          rw [mul_add,mul_one,mul_inv_cancel₀ hn'.ne']
        _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left h (by positivity)
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ,pow_succ]
    calc
      _ ≤ ((n:ℝ)^n * Real.exp 1) * ((n:ℝ)+1) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
      _ ≤ (Real.exp 1 ^ n * n.factorial * Real.exp 1) * ((n:ℝ)+1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ih (by positivity)) (by positivity)
      _ = _ := by ring

/-- Quantitative linear bandwidth. The upper radius is 2N/exp(1) in
the angular frequency convention of the original planar Fourier map. -/
theorem low_band {N : ℕ} {ξ : Plane} (hξ : ‖ξ‖ ≤ 2 * (N:ℝ) / Real.exp 1) :
    ‖hat (field N) ξ‖ ≤ mass * (1/2 : ℝ)^N := by
  refine (factorial_tail N ξ).trans (mul_le_mul_of_nonneg_left ?_ mass_nonneg)
  rw [div_le_iff₀ (by positivity : 0 < (N.factorial:ℝ))]
  have hr : ‖ξ‖ / 4 ≤ (1/2 : ℝ) * ((N:ℝ) / Real.exp 1) := by
    refine (div_le_div_of_nonneg_right hξ (show (0:ℝ) ≤ 4 by norm_num)).trans_eq ?_
    ring
  refine (pow_le_pow_left₀ (by positivity) hr N).trans ?_
  rw [mul_pow,div_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_pow,div_le_iff₀ (by positivity : 0 < Real.exp 1 ^ N),mul_comm (N.factorial:ℝ)]
  exact elementary_factorial N

/-- All constants are fixed before the integer order and the continuous
frequency are selected. -/
theorem mode_family :
    ∃ E C : ℝ, 0 < E ∧ 0 < C ∧ ∀ N : ℕ, 0 < N →
      ContDiff ℝ ∞ (mode N) ∧ HasCompactSupport (mode N) ∧
      (∀ z : Plane, ‖z‖ ≤ 1/12 ∨ 1/4 ≤ ‖z‖ → mode N z = 0) ∧
      (∀ z : Plane, |mode N z| ≤ 1) ∧
      (∫ z : Plane, (mode N z)^2) = E ∧
      (∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z, mode N (rot u z) = -mode N z) ∧
      ∀ ξ : Plane, ‖ξ‖ ≤ 2 * (N:ℝ) / Real.exp 1 →
        ‖hat (field N) ξ‖ ≤ C * (1/2:ℝ)^N := by
  obtain ⟨E,hE,he⟩ := energy_constant
  refine ⟨E,mass+1,hE,by linarith [mass_nonneg],?_⟩
  intro N hN
  exact ⟨mode_smooth N,mode_compact N,fun _ => mode_zero N,mode_bound N,he N hN,
    sign_rotation hN,fun ξ hξ => (low_band hξ).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩

#print axioms tail_integrable
#print axioms hat_eq_tail
#print axioms tail_bound
#print axioms mass_nonneg
#print axioms factorial_tail
#print axioms elementary_factorial
#print axioms low_band
#print axioms mode_family
end Helmholtz.Concentration.Angular
end
