import Helmholtz.P1Fourier

/-! Lemma 4.7 lines 1163–1174. C. The low spectrum is constructed
from an arbitrary L² signal, not an assumed integrable function.
The cutoff uses the Mathlib Fourier normalization, as in P1Fourier. -/
noncomputable section
open MeasureTheory Helmholtz.Nontrapping Helmholtz.P1Fourier Helmholtz.P1Tail
open scoped FourierTransform SchwartzMap
namespace Helmholtz.P1Low

def low (β : 𝓢(Plane,ℂ)) (h ε : ℝ) (v : Signal) (ξ : Plane) : ℂ :=
  β ((h/ε) • ξ) * (𝓕 v) ξ

theorem support_low (β : 𝓢(Plane,ℂ)) {h ε : ℝ} (hh : 0 < h) (he : 0 < ε)
    (hs : ∀ y, 2 < ‖y‖ → β y = 0) (v : Signal) (ξ : Plane) :
    low β h ε v ξ ≠ 0 → ‖ξ‖ ≤ 2*ε/h := by
  contrapose!
  intro hx
  have hy : 2 < ‖(h/ε) • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      lt_div_iff₀ he, mul_comm h]
    exact (div_lt_iff₀ hh).mp hx
  simp [low,hs _ hy]

/-- An L¹ Cauchy–Schwarz inequality without any nonzero-norm restriction. -/
theorem l1_product (u v : Plane → ℂ)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun x => u x * v x) ∧
    (∫ x, ‖u x * v x‖) ≤ ‖hu.toLp u‖ * ‖hv.toLp v‖ := by
  have hu' := hu.norm
  have hv' := hv.norm
  let U := hu'.toLp (fun x => ‖u x‖)
  let V := hv'.toLp (fun x => ‖v x‖)
  have he : (∫ x, ‖u x * v x‖) = inner ℝ U V := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu'.coeFn_toLp,hv'.coeFn_toLp] with x hx hy
    change ‖u x * v x‖ = inner ℝ (U x) (V x)
    change U x = ‖u x‖ at hx
    change V x = ‖v x‖ at hy
    rw [hx,hy,Real.inner_apply,norm_mul,mul_comm]
  constructor
  · exact hu.integrable_mul hv
  · rw [he]
    have h := real_inner_le_norm U V
    simpa only [U,V,Lp.norm_toLp,eLpNorm_norm] using h

def budget (β : 𝓢(Plane,ℂ)) (ε : ℝ) : ℝ :=
  ε * Real.sqrt (∫ ξ, ‖β ξ‖^2)

theorem low_bound (β : 𝓢(Plane,ℂ)) {h ε : ℝ} (hh : 0 < h) (he : 0 < ε)
    (v : Signal) :
    Integrable (low β h ε v) ∧
      (∫ ξ, ‖low β h ε v ξ‖) ≤ budget β ε * h⁻¹ * ‖v‖ := by
  let u := fun ξ : Plane => β ((h/ε) • ξ)
  have hu : MemLp u 2 volume := by
    have hc : Continuous u := β.continuous.comp (show Continuous (fun ξ : Plane => (h/ε) • ξ) by fun_prop)
    rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
    exact (β.memLp 2 volume).norm.integrable_sq.comp_smul (div_pos hh he).ne'
  have hscale : ‖hu.toLp u‖ = budget β ε * h⁻¹ := by
    have hnorm : ‖hu.toLp u‖^2 = ∫ x, ‖u x‖^2 := by
      rw [signal_energy]
      exact integral_congr_ae (hu.coeFn_toLp.mono fun _ hx => by dsimp only; rw [hx])
    have hchange := Measure.integral_comp_smul_of_nonneg volume
      (fun y => ‖β y‖^2) (h/ε) (hR:=by positivity)
    simp only [Plane, finrank_euclideanSpace, Fintype.card_fin,smul_eq_mul] at hchange
    have hi : 0 ≤ ∫ ξ, ‖β ξ‖^2 := integral_nonneg (fun _ => sq_nonneg _)
    apply (sq_eq_sq₀ (norm_nonneg _) (by unfold budget; positivity)).mp
    unfold u at hnorm
    rw [hnorm,hchange,budget,mul_pow,mul_pow,Real.sq_sqrt hi]
    field_simp
  obtain ⟨hi,hb⟩ := l1_product u (𝓕 v : Signal) hu (Lp.memLp (𝓕 v))
  rw [hscale, Lp.toLp_coeFn, Lp.norm_fourier_eq] at hb
  exact ⟨hi,hb⟩

theorem measured_tail {ε δ h A : ℝ} (hd : 0 < δ) (hh : 0 < h) (he : 0 < ε)
    (m : ℕ) (ha : 0 ≤ A) {K : Set Plane} (hk : IsCompact K)
    (a β : 𝓢(Plane,ℂ)) (hK : tsupport (a : Plane → ℂ) ⊆ K)
    (hs : ∀ y, 2 < ‖y‖ → β y = 0) (v : Signal)
    (hder : ∀ j ≤ 40*(m+4), ∀ y ∈ K, ‖iteratedFDeriv ℝ j a y‖ ≤
      A*h^(-(39/40:ℝ)*(40*((m:ℝ)+4)))) :
    let N := 40*(m+4)
    (∫ x in exterior ((2*ε+δ)/h), ‖𝓕 (fun z => a z * 𝓕⁻ (low β h ε v) z) x‖) ≤
      ((2^N * factor N * (volume.real K * A)) * budget β ε *
        δ^(3-40*((m:ℝ)+4)) * P1Short.massZ) * h^m * ‖v‖ := by
  obtain ⟨hi,hb⟩ := low_bound β hh he v
  exact low_multiplier hd hh m ha (by unfold budget; positivity) (norm_nonneg v)
    hk a hK hi (support_low β hh he hs v) hb hder

#print axioms support_low
#print axioms l1_product
#print axioms low_bound
#print axioms measured_tail
end Helmholtz.P1Low
end

