import NextB2Average

/-! Three derivative coefficient budgets, uniform in an incoming
ray parameter. The variable dependence need only be measurable. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data MeasureTheory Filter FourierTransform Real
open Helmholtz.P1S5Riesz (phase phase_norm)
open scoped Topology
set_option maxHeartbeats 1900000

def Cubic (a : Plane → ℂ) (D : ℝ) :=
  ContDiff ℝ 3 a ∧ HasCompactSupport a ∧
    ∀ j ≤ 3, (∫ y : Plane, ‖iteratedFDeriv ℝ j a y‖) ≤ D

variable {a : Plane → ℂ} {D : ℝ}

theorem Cubic.integrable (h : Cubic a D) : Integrable a :=
  h.1.continuous.integrable_of_hasCompactSupport h.2.1

theorem Cubic.momentum (h : Cubic a D) (x : Plane) :
    ‖x‖^3 * ‖𝓕 a x‖ ≤ 32 * D := by
  have hi : ∀ (k n : ℕ), k ≤ (0:ℕ∞) → n ≤ (3:ℕ∞) →
      Integrable (fun v => ‖v‖^k * ‖iteratedFDeriv ℝ n a v‖) := by
    intro k n hk hn
    have he : k = 0 := by exact_mod_cast nonpos_iff_eq_zero.mp hk
    have hn' : n ≤ 3 := by exact_mod_cast hn
    subst k
    simp only [pow_zero,one_mul]
    exact ((h.1.continuous_iteratedFDeriv
      (by exact_mod_cast hn')).integrable_of_hasCompactSupport (h.2.1.iteratedFDeriv n)).norm
  have hm := Real.pow_mul_norm_iteratedFDeriv_fourier_le
    (f:=a) (K:=0) (N:=3) h.1 hi (k:=0) (n:=3) (by simp) (by simp) x
  rw [norm_iteratedFDeriv_zero] at hm
  refine hm.trans ?_
  have hb : (∑ p ∈ Finset.range (0+1) ×ˢ Finset.range (3+1),
      ∫ v : Plane, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 a v‖) ≤
      ∑ _p ∈ Finset.range (0+1) ×ˢ Finset.range (3+1), D := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hi',hj'⟩ := Finset.mem_product.mp hp
    have hx : p.1 = 0 := by simpa using hi'
    have hy : p.2 ≤ 3 := Nat.le_of_lt_succ (Finset.mem_range.mp hj')
    simpa only [hx,pow_zero,one_mul] using h.2.2 p.2 hy
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  simp
  ring

theorem Cubic.decay (h : Cubic a D) (hD : 0 ≤ D) (x : Plane) :
    ‖𝓕 a x‖ ≤ 256 * D / (1+‖x‖)^3 := by
  rw [le_div_iff₀ (by positivity)]
  have ht : ‖𝓕 a x‖ ≤ D :=
    (VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
      (innerₗ Plane) a x).trans (by simpa only [norm_iteratedFDeriv_zero] using h.2.2 0 (by omega))
  rcases le_total ‖x‖ 1 with he|he
  · refine (mul_le_mul ht (pow_le_pow_left₀ (by positivity)
      (show 1+‖x‖ ≤ 2 by linarith) 3) (by positivity) hD).trans ?_
    linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1+‖x‖ ≤ 2*‖x‖ by linarith) 3) (norm_nonneg _)).trans ?_
  rw [mul_pow]
  linarith [h.momentum x]

def envelope3 (D : ℝ) (z : Plane) := 256*D/(reach z)^3

theorem envelope3_nonneg (hd : 0 ≤ D) (z : Plane) : 0 ≤ envelope3 D z :=
  div_nonneg (mul_nonneg (by norm_num) hd) (pow_nonneg (reach_pos z).le _)

theorem envelope3_int (D : ℝ) : Integrable (envelope3 D) := by
  have he : envelope3 D = fun z : Plane => (256*D)*(1+‖z‖)^(-(3:ℝ)) := by
    funext z
    rw [envelope3,reach,div_eq_mul_inv,Real.rpow_neg (by positivity),
      show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  rw [he]
  exact (show Integrable (fun z : Plane => (1+‖z‖)^(-(3:ℝ))) from
    integrable_one_add_norm (by norm_num [Plane])).const_mul _

theorem envelope3_loss (D : ℝ) (z : Plane) :
    Real.sqrt (reach z)*envelope3 D z = (256*D)*tail z := by
  have hp := reach_pos z
  change Real.sqrt (reach z)*(256*D/reach z^3) = (256*D)*reach z^(-(5/2:ℝ))
  rw [div_eq_mul_inv,Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_neg hp.le]
  rw [show (-(5/2:ℝ)) = 1/2+(-((3:ℕ):ℝ)) by norm_num,Real.rpow_add hp]
  ring

theorem Cubic.hat_int (h : Cubic a D) (hd : 0 ≤ D) : Integrable (𝓕 a) :=
  (envelope3_int D).mono' (hat_cont h.integrable).aestronglyMeasurable
    (Eventually.of_forall fun z => h.decay hd z)

abbrev Coefficient := EndsE → Plane → ℝ
def cpx (k : Coefficient) (q : EndsE) (x : Plane) : ℂ := (k q x:ℂ)
def modes (k : Coefficient) (z : Plane) (q : EndsE) := 𝓕 (cpx k q) z
def osc (z x : Plane) := phase x (-z)

structure Amplitude (k : Coefficient) (D : ℝ) : Prop where
  budget : 0 ≤ D
  meas : Measurable (Function.uncurry k)
  jets : ∀ q, Cubic (cpx k q) D

variable {k : Coefficient}

theorem Amplitude.mode_bound (h : Amplitude k D) (z : Plane) (q : EndsE) :
    ‖modes k z q‖ ≤ envelope3 D z := (h.jets q).decay h.budget z

theorem osc_norm (z x : Plane) : ‖osc z x‖ = 1 := phase_norm _ _

theorem Amplitude.mode_meas (h : Amplitude k D) : Measurable (Function.uncurry (modes k)) := by
  have hm : Measurable (fun p : (Plane × EndsE) × Plane =>
      phase p.2 p.1.1*cpx k p.1.2 p.2) := by
    have hp : Continuous (fun p : (Plane × EndsE) × Plane => phase p.2 p.1.1) := by
      unfold phase;fun_prop
    exact hp.measurable.mul (Complex.continuous_ofReal.measurable.comp
      (h.meas.comp ((measurable_fst.snd).prodMk measurable_snd)))
  have he : Function.uncurry (modes k) = fun p : Plane × EndsE =>
      ∫ x, phase x p.1*cpx k p.2 x := by
    funext p
    rw [Function.uncurry,modes,Real.fourier_eq']
    rfl
  rw [he]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem Amplitude.invert (h : Amplitude k D) (q : EndsE) (x : Plane) :
    (∫ z, osc z x*modes k z q) = cpx k q x := by
  have hi := (h.jets q).integrable
  have hj := (h.jets q).hat_int h.budget
  have he := congrFun ((h.jets q).1.continuous.fourierInv_fourier_eq hi hj) x
  rw [Real.fourierInv_eq'] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with z
  change phase x (-z) * 𝓕 (cpx k q) z = Complex.exp _ * 𝓕 (cpx k q) z
  unfold phase
  rw [inner_neg_right,real_inner_comm z x]
  congr 3
  ring

theorem Amplitude.size (h : Amplitude k D) (q : EndsE) (x : Plane) :
    |k q x| ≤ ∫ z, envelope3 D z := by
  have hh : ‖cpx k q x‖ = |k q x| := by simp [cpx]
  rw [← hh,← h.invert q x]
  refine norm_integral_le_of_norm_le (envelope3_int D) ?_
  filter_upwards with z
  rw [norm_mul,osc_norm,one_mul]
  exact h.mode_bound _ _

end Helmholtz.Simple.Upper.HalfOrder
end
