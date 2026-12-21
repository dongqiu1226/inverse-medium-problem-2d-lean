import P1S5RealTrace

/-!
Class C. Lemma 5.9, source/main.tex 3102–3112.
The optical cone determines the Hilbert transform sign. Keeping
the factor η in front avoids assigning a sign at its origin.
-/
noncomputable section
namespace Helmholtz.P1S5Slice
open Helmholtz.Concentration Helmholtz.Concentration.Lines Helmholtz.P1S5Cone
open MeasureTheory Real Filter Set
open scoped Topology FourierTransform ComplexConjugate
set_option maxHeartbeats 1450000

theorem hat_real {G : Plane → ℂ} (hi : Integrable G volume) (ξ : Plane) :
    hat (realPart G) ξ = (hat G ξ + conj (hat G (-ξ))) / 2 := by
  have hcon : Integrable (fun z => conj (modulated G (-ξ) z)) volume := by
    have hh := modulated_integrable hi (-ξ)
    exact hh.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable
      hh.aestronglyMeasurable) (Eventually.of_forall fun z => by simp)
  have hid (z : Plane) : modulated (realPart G) ξ z =
      (modulated G ξ z + conj (modulated G (-ξ) z)) / 2 := by
    change wave (inner ℝ z ξ) * ((G z).re : ℂ) = _
    unfold modulated
    rw [Complex.re_eq_add_conj, map_mul, phase_conj, ← mul_add, mul_div_assoc]
  let N : ℂ := ((2*Real.pi : ℝ) : ℂ)⁻¹
  have hn : conj N = N := by
    unfold N
    rw [map_inv₀, Complex.conj_ofReal]
  change N * (∫ z, modulated (realPart G) ξ z) =
    (N * (∫ z, modulated G ξ z) + conj (N * (∫ z, modulated G (-ξ) z))) / 2
  simp_rw [hid]
  rw [integral_div, integral_add (modulated_integrable hi ξ) hcon, integral_conj,
    map_mul, hn, ← mul_add, mul_div_assoc]

variable {G : Plane → ℂ} {c : ℝ} {D : ℕ}

theorem cone_int (hg : ConeDecay G c D) (hd : 4 ≤ D) : Integrable G := by
  have he : test G (upVec 0) = G := by funext z; simp [test]
  simpa only [he] using test_int hg hd (by omega : 0 < D)

theorem below (hg : ConeDecay G c D) (hc : 0 < c) {ξ : Plane} (hξ : ξ 1 < 0) :
    hat G ξ = 0 := by
  by_contra h
  have he : |ξ 0| / c ≤ ξ 1 := hg.1 (subset_closure
    (show ξ ∈ Function.support (hat G) from h))
  exact (not_lt.mpr ((div_nonneg (abs_nonneg _) hc.le).trans he)) hξ

theorem cone_symbol (hg : ConeDecay G c D) (hc : 0 < c) (hd : 4 ≤ D) (ξ : Plane) :
    Complex.I * (ξ 1:ℂ) * hat (realPart G) ξ =
      -((|ξ 1|:ℝ):ℂ) * hat (imagPart G) ξ := by
  rw [hat_real (cone_int hg hd),hat_imaginary (cone_int hg hd)]
  simp only [div_eq_mul_inv,mul_inv,Complex.inv_I]
  rcases lt_trichotomy (ξ 1) 0 with h|h|h
  · rw [below hg hc h,abs_of_neg h,Complex.ofReal_neg]
    ring
  · simp [h]
  rw [below hg hc (show (-ξ) 1 < 0 by simpa using neg_lt_zero.mpr h),map_zero,abs_of_pos h]
  ring

theorem base_symbol (hg : ConeDecay G c D) (hd : 4 ≤ D) (v t : ℝ) :
    𝓕 (realTrace G v 0) t = ((2*π:ℝ):ℂ) * hat (realPart G) !₂[(2*π*t)*v,2*π*t] := by
  have hi : Integrable (realPart G) := proj.integrable_comp (cone_int hg hd)
  have h := slant_formula hi v 0 (2*π*t)
  rw [sub_zero,mul_comm v] at h
  have hp : ((2*π:ℝ):ℂ) ≠ 0 := by exact_mod_cast (show (2:ℝ)*π ≠ 0 by positivity)
  rw [h,mul_inv_cancel_left₀ hp,trace_zero hg hd,Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul]
  unfold wave
  congr 2
  push_cast
  ring

theorem differentiated_symbol (hg : ConeDecay G c D) (hc : 0 < c) (hd : 4 ≤ D) (v t : ℝ) :
    𝓕 (realTrace G v 1) t = -((2*π:ℝ):ℂ) * ((|2*π*t|:ℝ):ℂ) *
      hat (imagPart G) !₂[(2*π*t)*v,2*π*t] := by
  let ξ : Plane := !₂[(2*π*t)*v,2*π*t]
  have he : ξ 1 = 2*π*t := rfl
  have ht := cone_symbol hg hc hd ξ
  rw [he] at ht
  rw [trace_fourier hg hd (by omega : 0+1 < D),base_symbol hg hd]
  have H : ((2*π:ℝ):ℂ) * (Complex.I * ((2*π*t:ℝ):ℂ) * hat (realPart G) ξ) =
      -((2*π:ℝ):ℂ) * ((|2*π*t|:ℝ):ℂ) * hat (imagPart G) ξ := by rw [ht]; ring
  refine Eq.trans ?_ H
  unfold ξ
  push_cast
  ring

#print axioms hat_real
#print axioms cone_int
#print axioms below
#print axioms cone_symbol
#print axioms base_symbol
#print axioms differentiated_symbol
end Helmholtz.P1S5Slice
end
