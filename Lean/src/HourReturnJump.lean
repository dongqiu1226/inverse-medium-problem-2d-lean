import HourDivided
import HourDPhysicalWindow

/- Lemma 4.3 with a nonconstant spectral cutoff. The incoming and
outgoing resolvents are tested on the same disk. No assumption that
χ(E) be nonzero or equal to one is needed. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set Filter MeasureTheory
open scoped Real Topology InnerProduct ComplexConjugate ContDiff
open Helmholtz.Direct.Cut (Jump Resolvent Synthesis)
open Helmholtz.WaveWindow.Control (Canonical Contrast Eligible)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball)
open Helmholtz.HourD (ClassicalFacts canonical_free)
open Helmholtz.P1S4Profile (Profile)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Φ : Coordinates μ} {p : Ω → ℝ} {χ «ω» : ℝ → ℝ}
    {Λ h E T S k a A b C M : ℝ} {P Q H : Op} {U : ℝ → Op} {m : Plane → ℝ}
    {Y : Radial.Profile} {R V : Resolvent} {u z f : Signal}

def Inside (S : ℝ) (v : Signal) := ∀ᵐ x : Plane, x ∉ ball S → v x = 0

theorem Inside.root {v : Signal} (hs : Inside S v) (w : Weights m) : Inside S (w.T v) := by
  filter_upwards [hs,w.root v] with x hx he hn
  rw [he,hx hn,mul_zero]

theorem Inside.test {v : Signal} (hs : Inside S v) (u : Signal) :
    inner ℂ v (restrictDisk S u) = inner ℂ v u := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hs,restrictDisk_ae S u] with x hx he
  by_cases h : x ∈ ball S
  · rw [he,indicator_of_mem h]
  rw [hx h,inner_zero_left,inner_zero_left]

theorem scaled_lap (c : ClassicalFacts Y) (lap : FreeLAP Y) (ha : 0 < a)
    (he : Eligible a m) (hh : 0 < h) (hu : h ≤ 1) (hk : 0 < k) (hb : h*k ≤ b)
    (hE : (h*k)^2 = E) (hS : 3/2 < S) (hp : Contrast m 1 V) (hP : ‖V‖ ≤ M)
    (hr : Canonical R m k S) (hA : 0 ≤ A) (hR : ‖R‖ ≤ A/k)
    (hc : 0 ≤ C) (hf : Inside S f) {lambda₀ : ℂ}
    (hst : stationary m h (E:ℂ) u (lambda₀ • f+z)) (hz : freeSmall Y S k h C f z) :
    ‖(E:ℂ) • restrictDisk S u - outgoing k R (lambda₀ • f)‖ ≤ transferCost A M b C S * ‖f‖ := by
  obtain ⟨G,hg⟩ := canonical_free c.nicholson c.relations c.green hk hS
  have hs : Inside S (lambda₀ • f) := by
    filter_upwards [hf,Lp.coeFn_smul lambda₀ f] with x hx he hx'
    rw [he,Pi.smul_apply,hx hx',smul_zero]
  have hi := lap_cut c lap hh hk hE hS he hp hg hs hst hz.1
  have ht := residual_norm_on_disk (show 0 ≤ C*h*‖f‖ by positivity) hi hz.2
  rw [resolvent_error c ha he hr hg hp]
  exact residual_gain hh hu hk hb hA hR hP hc ht

theorem half_stationary (w : Weights m) (hn : ∀ x, 0 < m x)
    (onto : Function.Surjective Φ) (hp : Measurable p)
    (rep : ∀ x y, operator w h x y ↔ spectralGraph Φ p x y)
    (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (mask : Mult Φ (energyMask p Λ) P) (clip : Mult Φ (clipped p Λ) Q) (hΛ : 0 ≤ Λ)
    (hH : Mult Φ (fun ξ => (χ (p ξ):ℂ)) H) (hc : Profile χ)
    (hs : ∀ s, Λ < |s| → χ s = 0)
    (hw : ContDiff ℝ 1 «ω») (h0 : «ω» 0 = 1) (ht : «ω» T = 0) (E : ℝ) :
    ∃ J : Op, SymmetricMap J ∧ ∀ v,
      stationary m h (E:ℂ) (w.B (halfResolvent U h E T «ω» (H v) + J v))
        ((χ E:ℂ) • w.T v + remainderSource w U H «ω» h E T (w.T v)) := by
  obtain ⟨_,_,hq⟩ := full_graph (operator_positive w hn h) onto hp rep ev mask clip hΛ hH hc hs hw h0 ht
  obtain ⟨J,_,hj,hJ⟩ := hq E
  refine ⟨J,hj,fun v => ?_⟩
  rw [stationary_iff w hn,remainderSource,inverse_root w hn,root_inverse w hn,
    map_add,map_smul,inverse_root w hn,inverse_root w hn]
  exact hJ v

def outgoingPair (w : Weights m) (R : Resolvent) (h χ₀ : ℝ) (x y : Signal) :=
  (χ₀:ℂ) * ((h:ℂ)^2)⁻¹ * inner ℂ (w.T x) (R (w.T y))

theorem half_pair (w : Weights m) {x y v : Signal} {B : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hE : (h*k)^2 = E) (hx : Inside S x)
    (hn : ∀ x, 0 < m x) (lambda₀ : ℝ)
    (hg : ‖(E:ℂ) • restrictDisk S (w.B v) - outgoing k R ((lambda₀:ℂ) • w.T y)‖ ≤ B) :
    ‖outgoingPair w R h lambda₀ x y - inner ℂ x v‖ ≤ ‖w.T x‖ * B / E := by
  have he : 0 < E := by rw [← hE]; positivity
  have ht := ((norm_inner_le_norm (𝕜:=ℂ) (w.T x) _).trans
    (mul_le_mul_of_nonneg_left hg (norm_nonneg _)))
  rw [inner_sub_right,inner_smul_right,(hx.root w).test,spatial_symmetric w.root,
    root_inverse w hn,outgoing,ContinuousLinearMap.smul_apply,map_smul,inner_smul_right,
    inner_smul_right] at ht
  have hscale : (E:ℂ) * (inner ℂ x v - outgoingPair w R h lambda₀ x y) =
      (E:ℂ) * inner ℂ x v - (k:ℂ)^2 * ((lambda₀:ℂ) * inner ℂ (w.T x) (R (w.T y))) := by
    unfold outgoingPair
    rw [← hE]
    push_cast
    have h₀ := Complex.ofReal_ne_zero.mpr hh.ne'
    field_simp <;> ring
  rw [← hscale,norm_mul,Complex.norm_real,Real.norm_of_nonneg he.le] at ht
  rw [norm_sub_rev,le_div_iff₀ he,mul_comm]
  exact ht

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
