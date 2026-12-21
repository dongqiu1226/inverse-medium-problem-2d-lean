import Helmholtz.Data

/-!
Class C, Lemma 5.5, source/main.tex 1659–1663.
Four spatial derivatives in L¹ suffice to dominate the first Fourier
moment by an integrable envelope on the plane.
-/
noncomputable section
namespace Helmholtz.P1S5Symbol
open Helmholtz.Data MeasureTheory FourierTransform Real Filter
set_option maxHeartbeats 1250000

def Symbol (a : Plane → ℂ) (D : ℝ) :=
  ContDiff ℝ 4 a ∧ HasCompactSupport a ∧
    ∀ j ≤ 4, (∫ y : Plane, ‖iteratedFDeriv ℝ j a y‖) ≤ D

def envelope (D : ℝ) (x : Plane) : ℝ :=
  1280 * D * (1 + ‖x‖)^(-(3:ℝ))

variable {a : Plane → ℂ} {D : ℝ}

theorem Symbol.integrable (h : Symbol a D) : Integrable a :=
  h.1.continuous.integrable_of_hasCompactSupport h.2.1

theorem Symbol.momentum (h : Symbol a D) (x : Plane) :
    ‖x‖^4 * ‖𝓕 a x‖ ≤ 80 * D := by
  have hi : ∀ (k n : ℕ), k ≤ (0:ℕ∞) → n ≤ (4:ℕ∞) →
      Integrable (fun v => ‖v‖^k * ‖iteratedFDeriv ℝ n a v‖) := by
    intro k n hk hn
    have he : k = 0 := by exact_mod_cast nonpos_iff_eq_zero.mp hk
    have hn' : n ≤ 4 := by exact_mod_cast hn
    subst k
    simp only [pow_zero,one_mul]
    exact ((h.1.continuous_iteratedFDeriv
      (by exact_mod_cast hn')).integrable_of_hasCompactSupport (h.2.1.iteratedFDeriv n)).norm
  have hm := Real.pow_mul_norm_iteratedFDeriv_fourier_le
    (f:=a) (K:=0) (N:=4) h.1 hi (k:=0) (n:=4) (by simp) (by simp) x
  rw [norm_iteratedFDeriv_zero] at hm
  refine hm.trans ?_
  have hb : (∑ p ∈ Finset.range (0+1) ×ˢ Finset.range (4+1),
      ∫ v : Plane, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 a v‖) ≤
      ∑ _p ∈ Finset.range (0+1) ×ˢ Finset.range (4+1), D := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hi',hj'⟩ := Finset.mem_product.mp hp
    have hx : p.1 = 0 := by simpa using hi'
    have hy : p.2 ≤ 4 := Nat.le_of_lt_succ (Finset.mem_range.mp hj')
    simpa only [hx,pow_zero,one_mul] using h.2.2 p.2 hy
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  simp
  ring

theorem Symbol.decay (h : Symbol a D) (hD : 0 ≤ D) (x : Plane) :
    ‖𝓕 a x‖ ≤ 1280 * D / (1+‖x‖)^4 := by
  rw [le_div_iff₀ (by positivity)]
  have ht : ‖𝓕 a x‖ ≤ D :=
    (VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
      (innerₗ Plane) a x).trans (by simpa only [norm_iteratedFDeriv_zero] using h.2.2 0 (by omega))
  rcases le_total ‖x‖ 1 with he|he
  · refine (mul_le_mul ht (pow_le_pow_left₀ (by positivity)
      (show 1+‖x‖ ≤ 2 by linarith) 4) (by positivity) hD).trans ?_
    linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1+‖x‖ ≤ 2*‖x‖ by linarith) 4) (norm_nonneg _)).trans ?_
  rw [mul_pow]
  linarith [h.momentum x]

theorem Symbol.first_moment (h : Symbol a D) (hD : 0 ≤ D) (x : Plane) :
    (1+‖x‖) * ‖𝓕 a x‖ ≤ envelope D x := by
  refine (mul_le_mul_of_nonneg_left (h.decay hD x) (by positivity)).trans_eq ?_
  rw [envelope,Real.rpow_neg (by positivity),show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
    Real.rpow_natCast]
  have hx : 0 < 1+‖x‖ := by positivity
  field_simp

theorem envelope_integrable (D : ℝ) : Integrable (envelope D) := by
  have hi : Integrable (fun x : Plane => (1+‖x‖)^(-(3:ℝ))) :=
    integrable_one_add_norm (by norm_num [Plane])
  exact hi.const_mul _

theorem Symbol.hat_int (h : Symbol a D) (hD : 0 ≤ D) : Integrable (𝓕 a) := by
  have hc : Continuous (𝓕 a) := VectorFourier.fourierIntegral_continuous
    (L := innerₗ Plane) Real.continuous_fourierChar continuous_inner h.integrable
  refine (envelope_integrable D).mono' hc.aestronglyMeasurable (Eventually.of_forall ?_)
  intro x
  exact (le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg x])).trans
    (h.first_moment hD x)

#print axioms Symbol.integrable
#print axioms Symbol.momentum
#print axioms Symbol.decay
#print axioms Symbol.first_moment
#print axioms envelope_integrable
#print axioms Symbol.hat_int
end Helmholtz.P1S5Symbol
end
