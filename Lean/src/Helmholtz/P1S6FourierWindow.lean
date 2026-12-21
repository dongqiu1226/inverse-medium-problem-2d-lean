import Helmholtz.P1S6PhaseSample

/-! Lemma 6.2, lines 2310–2332. Class C. The limiting local Fourier support can only decrease after multiplying by a physical ripple. The input may have polynomial growth and hN only needs to converge to zero. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone


variable (M : Model ℂ) {t N : ℕ → ℝ} {u : ℕ → Waves area} {x : ℂ × ℂ}

def silent (t : ℕ → ℝ) (u : ℕ → Waves area) (x : ℂ × ℂ) :=
  ∃ r : ℝ, 0 < r ∧ ∀ φ : C(ℂ,ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Function.support φ ⊆ Metric.ball x.1 r →
    ∀ d : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ ξ ∈ Metric.ball x.2 r,
      ‖sample φ (t i) ξ (u i)‖ ≤ C * t i ^ d

theorem offset_small (ha : Tendsto (fun i => t i * N i) atTop (𝓝 0)) :
    Tendsto (fun i => offset M (t i) (N i)) atTop (𝓝 0) := by
  simpa only [offset,zero_smul] using ha.smul (tendsto_const_nhds (x:=riesz ℂ M.ℓ))

theorem enlarge {r : ℝ} {z ξ w : ℂ} (hz : ξ ∈ Metric.ball z (r/2)) (hw : ‖w‖ < r/2) :
    ξ+w ∈ Metric.ball z r := by
  rw [Metric.mem_ball] at hz ⊢
  have he : dist (ξ+w) ξ = ‖w‖ := by rw [dist_eq_norm,add_sub_cancel_left]
  linarith [dist_triangle (ξ+w) ξ z]

theorem clear_ripple (ht : ∀ i, 0 < t i)
    (ha : Tendsto (fun i => t i * N i) atTop (𝓝 0)) (hu : silent t u x) :
    silent t (fun i => waveOp area coordinates M (N i) (u i)) x := by
  obtain ⟨r,hr,h⟩ := hu
  refine ⟨r/2,half_pos hr,fun φ hφ hc hs d => ?_⟩
  have h₁ : ContDiff ℝ ∞ (φ * envelope M : C(ℂ,ℝ)) := hφ.mul M.sc
  have h₂ : HasCompactSupport (φ * envelope M : C(ℂ,ℝ)) := hc.mul_right
  have h₃ : Function.support (φ * envelope M : C(ℂ,ℝ)) ⊆ Metric.ball x.1 r := by
    intro z hz
    refine Metric.ball_subset_ball (half_le_self hr.le) (hs ?_)
    exact fun he => hz (by rw [ContinuousMap.mul_apply,he,zero_mul])
  obtain ⟨C,hC⟩ := h _ h₁ h₂ h₃ d
  refine ⟨C,?_⟩
  have he := (offset_small M ha).eventually (Metric.ball_mem_nhds (0:ℂ) (half_pos hr))
  filter_upwards [he,hC] with i hi hj
  rw [dist_zero_right] at hi
  intro ξ hξ
  have hf : ‖offset M (t i) (-(N i))‖ < r/2 := by
    simpa only [offset,mul_neg,neg_smul,norm_neg] using hi
  have hp := hj _ (enlarge hξ hi)
  have hm := hj _ (enlarge hξ hf)
  have hh := (norm_add_le _ _).trans (add_le_add hp hm)
  rw [← sample_shift M (ht i),norm_mul,Complex.norm_ofNat] at hh
  linarith


#print axioms silent
#print axioms offset_small
#print axioms enlarge
#print axioms clear_ripple
end Cone
end Helmholtz.Instability.P1HS

