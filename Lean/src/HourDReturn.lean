import HourDPhaseCut
import HourFSpectralPositive

/-! Natural orders for the density jump. The compact spectral
multiplier is allowed to vary over the energy interval; there is
no plateau condition on it. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate ContDiff
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Paper.Window (coneSymbol HankelProfile)
open Helmholtz.Paper.WKB (DivergenceRule)
open Helmholtz.P1S4Actual (Pure fixedOp)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball)

variable {Y : Radial.Profile} {F : ℝ → ℂ} {ψ : Symbol} {m : ℝ → Plane → ℝ}
  {W : Op} {χ «ω» : ℝ → ℝ} {h a d r R T T₀ S J : ℝ}

def terminalRapid (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (ψ : Symbol)
    (W : Op) (S T₀ T : ℝ) : Prop :=
  ∀ N : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc T₀ T,
    ∀ f : Signal, (∀ᵐ y : Plane, y ∉ ball S → f y = 0) →
      ∃ v : Signal, ‖v‖ ≤ D*h^N*‖f‖ ∧
        (ContinuousLinearMap.id ℂ Signal - fixedOp ψ h)
          (Helmholtz.P1S4Resolvent.operator m χ h t f) = W v

theorem terminal_order (hr : terminalRapid m χ ψ W S T₀ T)
    (ho : ∀ t ∈ Ioc 0 T, deriv «ω» t ≠ 0 → T₀ ≤ t) (q : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      terminalEstimate m χ «ω» h T S D q (fixedOp ψ h) W := by
  obtain ⟨N,hN⟩ := exists_nat_gt q
  obtain ⟨D,hD,h⟩ := hr N
  refine ⟨D,hD,?_⟩
  filter_upwards [h,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with s hs hp hu
  intro t ht hd f hf
  obtain ⟨v,hv,he⟩ := hs t ⟨ho _ ht hd,ht.2⟩ f hf
  have hq : s^N ≤ s^q := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hp (le_of_lt hu) hN.le
  exact ⟨v,hv.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hq hD.le) (norm_nonneg _)),he⟩

theorem inverse_ellipticity (hd : 0 < d) (he : Eligible d (m h)) (w : Weights (m h)) :
    ‖w.B‖ ≤ (Real.sqrt d)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [w.inverse f] with y hy
  rw [hy,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [one_div] using one_div_le_one_div_of_le (Real.sqrt_pos.mpr hd)
    (Real.sqrt_le_sqrt (he.2.1 y))

theorem actual_return (c : ClassicalFacts Y) (hd : DivergenceRule)
    (hf : HankelProfile 1 (Y 0) F) (hu : coneSymbol r R 1 (coneLift ψ))
    (hs : 3/2 < S) (hr : S < r) (hR : 0 < R)
    (ha : 0 < a) (b : ℝ) (ht : 0 ≤ T) (hw : ContDiff ℝ 1 «ω»)
    (ho : ∀ t ∈ Ioc 0 T, deriv «ω» t ≠ 0 → T₀ ≤ t)
    (hp : Pure ψ) (hW : spatial (decayWeight 1) W)
    (htm : terminalRapid m χ ψ W S T₀ T)
    (H : Helmholtz.P1S4Profile.Profile χ) (hd' : 0 < d) (hJ : 0 ≤ J) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), Eligible d (m h) →
      ∀ w : Weights (m h), ‖w.T‖ ≤ J →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
        {Φ : Coordinates μ} {p : Ω → ℝ} {U : ℝ → Op} {Q : Op},
      Function.Surjective Φ → Measurable p →
      (∀ x y, operator w h x y ↔ spectralGraph Φ p x y) →
      (∀ t, Mult Φ (phase p (1*t) h) (U t)) →
      Mult Φ (fun ξ => (χ (p ξ):ℂ)) Q →
      freeReturn Y w U Q «ω» a b h T S (K*h^(n+3)) := by
  obtain ⟨C,hC,hc⟩ := Helmholtz.P1S4Calculus.norm_bound H.smooth.continuous H.compact
  obtain ⟨Λ,hΛ⟩ := H.compact.isCompact.exists_bound_of_continuousOn
    (continuous_id : Continuous (fun s : ℝ => s)).continuousOn
  let L := max (max C J) (Real.sqrt d)⁻¹
  let q := ((n+3:ℕ):ℝ)
  obtain ⟨D,hD,ht'⟩ := terminal_order htm ho (q+5/2)
  obtain ⟨K,hK,h⟩ := exterior_return c hd hf hu hs hr hR (by norm_num : (1:ℝ)/2 < 1)
    ha b ht hw hD.le (show 0 ≤ L by unfold L; positivity) (show 0 ≤ q by unfold q; positivity)
  refine ⟨K,hK,?_⟩
  filter_upwards [ht',self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with s hterm hs' hu'
  intro he w hT Ω inst μ Φ p U Q onto hmeas rep ev hQ
  have hop := spectral_propagator_unrestricted (m := m) w
    (fun x => hd'.trans_le (he.2.1 x)) onto hmeas rep ev hQ H.smooth.continuous H.compact H.positive
  obtain ⟨Z,Z',_,_,_,hz⟩ := spectral_cutoffs onto hmeas |Λ| (abs_nonneg _)
  have hzero (ξ : Ω) (hy : |Λ| < |p ξ|) : (χ (p ξ):ℂ) = 0 := by
    by_contra hne
    have h' := hΛ _ (subset_tsupport χ (Complex.ofReal_ne_zero.mp hne))
    exact hy.not_ge (h'.trans (le_abs_self Λ))
  have hcap (t : ℝ) : ‖(U t).comp Q‖ ≤ L := by
    rw [hop]
    exact (hc _ s t).trans ((le_max_left C J).trans (le_max_left _ _))
  have hq := h s ⟨hs',le_of_lt hu'⟩ m d he χ U Q _ W w
    ((inverse_ellipticity (m := m) hd' he w).trans (le_max_right _ _))
    (hT.trans ((le_max_right C J).trans (le_max_left _ _)))
    (window_strong ev hz (abs_nonneg Λ) hQ hzero) hcap hop
    (fixed_quantized hp hs') hW hterm
  simpa only [q,Real.rpow_natCast] using hq

#print axioms terminal_order
#print axioms inverse_ellipticity
#print axioms actual_return
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
