import HourFTerminalWeights

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.P1S4Actual (Pure fixedOp lift)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Local (cutoff truncate cutoff_one cutoff_zero cutoff_mult)
open Helmholtz.Interfaces (Pair Smoothing LimitUniqueness Trajectory)
open Helmholtz.ShortSymbol (Symbol)


open Helmholtz.P1S4Resolvent (IsResolvent resolves resolvent)
open Helmholtz.P1S4Calculus (energy time propagator)
open Helmholtz.Instability.P1Strip (Test)

/-- Even cosine spectral inversion and the finite-speed theorem for
the wave equation. The normalization here is cos(2πs√P), so the
radius grows by at most 2πh|s|/√c. The statement is for one graph
at a time and all even compact tests vanishing at zero. -/
def CosineLaw : Prop :=
  ∀ (m : Plane → ℝ) (J : Op) (h c M : ℝ), 0 < h → 0 < c → 0 < M →
    ContDiff ℝ ∞ m → (∀ x, c ≤ m x ∧ m x ≤ M) → IsResolvent m h J → IsSelfAdjoint J →
    ∃ C : ℝ → Op, (∀ s, ‖C s‖ ≤ 1) ∧
      (∀ S > 0, ∀ f : Signal, (∀ᵐ y : Plane, y ∉ ball S → f y = 0) →
        ∀ s, ∀ᵐ y : Plane, S+2*π*h/Real.sqrt c*|s| < ‖y‖ → C s f y = 0) ∧
      ∀ g : ℝ → ℂ, Test g → g 0 = 0 → (∀ x, g (-x) = g x) →
        ∀ f k : Signal, inner ℂ k (cfc (fun z : ℂ => g (Real.sqrt (energy z))) J f) =
          ∫ s : ℝ, 𝓕 g s * inner ℂ k (C s f)

variable {χ : ℝ → ℝ} {m : ℝ → Plane → ℝ} {S T h t c s : ℝ} {W : Op}

theorem zero_band (H : Profile χ) {s : ℝ} (hs : s ≤ 0) : χ s = 0 := by
  by_contra hn
  exact hs.not_gt (H.positive (subset_tsupport _ hn))

theorem cosine_symbol (H : Profile χ) (h t : ℝ) :
    time χ h t = fun z : ℂ =>
      chirp (-t/h) (squaredBand χ) (Real.sqrt (energy z)) := by
  funext z
  rcases le_total 0 (energy z) with hz|hz
  · simp only [time,chirp,squaredBand,Real.sq_sqrt hz,div_mul_eq_mul_div]
  · simp [time,chirp,squaredBand,Real.sqrt_eq_zero_of_nonpos hz,zero_band H hz,
      zero_band H (le_refl 0)]

theorem radius_weight (hs : 0 ≤ S) (hc : 0 < c) (hh : h ∈ Ioc (0:ℝ) 1) (s : ℝ) :
    1+(S+2*π*h/Real.sqrt c*|s|)^2 ≤
      (1+2*S^2+2*(2*π/Real.sqrt c)^2)*(1+s^2) := by
  let a := 2*π/Real.sqrt c
  have ha : 0 ≤ a := by unfold a; positivity
  have hh' : 0 ≤ h := hh.1.le
  have h₁ : 2*π*h/Real.sqrt c ≤ a := by
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hh.2)
      (Real.sqrt_nonneg _)
  have h₂ : 0 ≤ S+2*π*h/Real.sqrt c*|s| := by positivity
  have h₃ : S+2*π*h/Real.sqrt c*|s| ≤ S+a*|s| := by gcongr
  refine (add_le_add le_rfl (pow_le_pow_left₀ h₂ h₃ 2)).trans ?_
  have h₄ : (S+a*|s|)^2 ≤ 2*S^2+2*a^2*s^2 := by
    have e := sq_nonneg (S-a*|s|)
    rw [sub_sq,mul_pow,sq_abs] at e
    rw [add_sq,mul_pow,sq_abs]
    linarith
  change 1+(S+a*|s|)^2 ≤ (1+2*S^2+2*a^2)*(1+s^2)
  nlinarith [sq_nonneg (S*s),sq_nonneg s,sq_nonneg a]

theorem second_moment (law : CosineLaw) (hm : Smoothing m) (H : Profile χ)
    (hs : 0 < S) (hT : 0 ≤ T) (hw : spatial (decayWeight 1) W) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      ∀ f : Signal, (∀ᵐ y : Plane, y ∉ ball S → f y = 0) → ∀ k : Signal,
      ‖inner ℂ (Helmholtz.P1S4Resolvent.operator m χ h t f) k‖ ≤
        D/h^4*‖f‖*‖W (W k)‖ := by
  obtain ⟨c,M,hc,hM,hg⟩ := hm.1
  obtain ⟨D,hD,hd⟩ := chirp_weight H hT
  let A := 1+2*S^2+2*(2*π/Real.sqrt c)^2
  have hA : 0 < A := by unfold A; positivity
  refine ⟨D*A*π,by positivity,?_⟩
  filter_upwards [hg,resolves hm,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with h hg' hj hh h1 t ht f hf k
  have h₀ : 0 < h := hh
  have hh' : h ∈ Ioc (0:ℝ) 1 := ⟨h₀,(show h < 1 from h1).le⟩
  obtain ⟨C,hC,hprop,hinv⟩ := law (m h) _ h c M h₀ hc hM hg'.1 hg'.2 hj.1 hj.2
  let g := chirp (-t/h) (squaredBand χ)
  have he := hinv g (chirp_test (squared_test H) _)
    (by simp [g,chirp,squaredBand,zero_band H (le_refl 0)])
    (fun x => by simp [g,chirp,squaredBand]) f k
  rw [norm_inner_symm,
    Helmholtz.P1S4Resolvent.operator,propagator,cosine_symbol H,he]
  let B := D/h^4*A*‖f‖*‖W (W k)‖
  refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul B) ?_).trans_eq ?_
  · filter_upwards with s
    rw [norm_mul,norm_inner_symm]
    have ht' := compact_dual hw (hprop S hs f hf s) k
    have hc' : ‖C s f‖ ≤ ‖f‖ := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hC s))
    have ht'' : ‖inner ℂ (C s f) k‖ ≤ A*(1+s^2)*‖f‖*‖W (W k)‖ := by
      refine ht'.trans ?_
      gcongr
      exact radius_weight hs.le hc hh' s
    refine (mul_le_mul_of_nonneg_left ht'' (norm_nonneg _)).trans ?_
    change _ ≤ B*(1+s^2)⁻¹
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < 1+s^2)]
    have hle := mul_le_mul_of_nonneg_right (hd h hh' t ht s)
      (show 0 ≤ A*‖f‖*‖W (W k)‖ by positivity)
    unfold B g
    convert hle using 1 <;> ring
  · rw [integral_const_mul,integral_univ_inv_one_add_sq]
    unfold B
    ring

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal
end
