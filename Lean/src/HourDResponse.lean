import HourDComparison

/-!
Construct the signed physical response of an arbitrary real even
frequency cutoff by Schwartz inversion. The rescaling by 2π occurs
before inversion, as required by the definition of planeProfile.
-/
noncomputable section
open Set Filter MeasureTheory FourierTransform
open scoped Real Topology ComplexConjugate ContDiff SchwartzMap
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph

theorem actual_response : SchwartzResponse := by
  intro β hβ hs hp h₀
  let m (ξ : Plane) := (β (scaled 1 ξ):ℂ)
  have hk : HasCompactSupport m := scaled_compact
    (m := fun x => (β x:ℂ)) (hs.comp_left Complex.ofReal_zero) zero_lt_one
  have hd : ContDiff ℝ ∞ m :=
    Complex.ofRealCLM.contDiff.comp (hβ.comp ((contDiff_const (c := (2*π*1:ℝ))).smul (show ContDiff ℝ ∞ (id : Plane → Plane) from contDiff_id)))
  let M : 𝓢(Plane,ℂ) := hk.toSchwartzMap hd
  let k : 𝓢(Plane,ℂ) := 𝓕⁻ M
  have hi (x : Plane) : k x = inverseIntegral m x := by
    change 𝓕⁻ M x = _
    rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq',inverseIntegral]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [posPhase,real_inner_comm x ξ,smul_eq_mul]
    rfl
  have hm (ξ : Plane) : m (-ξ) = m ξ := by simp [m,scaled,hp]
  have he (x : Plane) : k (-x) = k x := by
    rw [hi,hi,inverseIntegral,inverseIntegral]
    conv_rhs => rw [← integral_neg_eq_self _ volume]
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [posPhase,inner_neg_left,inner_neg_right,hm]
  have hcon (x : Plane) : conj (k x) = k (-x) := by
    rw [hi,hi,inverseIntegral,inverseIntegral,← integral_conj]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [map_mul,show conj (m ξ) = m ξ from Complex.conj_ofReal _,posPhase,posPhase,
      inner_neg_left,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
    simp
  let b (x : Plane) := (k x).re
  have hr (x : Plane) : (b x:ℂ) = k x := Complex.conj_eq_iff_re.mp ((hcon x).trans (he x))
  refine ⟨b,fun x => (hr x).trans (hi x),fun x => congrArg Complex.re (he x),?_,k.integrable.re,?_⟩
  · apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,Complex.ofReal_one]
    simp_rw [hr]
    have hu : 𝓕 k (0:Plane) = 1 := by
      rw [show k = 𝓕⁻ M by rfl,fourier_fourierInv_eq]
      change m 0 = 1
      simp [m,scaled,h₀]
    rw [SchwartzMap.fourier_coe,Real.fourier_eq'] at hu
    simpa using hu
  · refine (k.integrable_pow_mul volume 2).congr ?_
    filter_upwards with x
    rw [← Real.norm_eq_abs,← Complex.norm_real,hr,mul_comm]

#print axioms actual_response
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
