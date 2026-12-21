import Helmholtz.P1S6FourierSupport

/-! Lemma 6.2, lines 2310–2332. Class C. Local Fourier support of a difference and vanishing on an open set, both for L² representatives on the physical disk. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone


variable {t : ℕ → ℝ} {u v : ℕ → Waves area} {p : ℂ × ℂ} {A : Op ℂ LocalOp}

theorem Moderate.sub (hu : Moderate t u) (hv : Moderate t v)
    (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ≤ 1) :
    Moderate t (fun i => u i - v i) := by
  obtain ⟨m,C,hC,h₁⟩ := hu
  obtain ⟨n,D,hD,h₂⟩ := hv
  refine ⟨m+n,C+D,add_nonneg hC hD,?_⟩
  filter_upwards [h₁,h₂] with i hi hj
  have hp := ht i
  have hb (r : ℕ) (hr : r ≤ m+n) : (t i ^ r)⁻¹ ≤ (t i^(m+n))⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_of_le_one hp.le (hs i) hr)
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (hi.trans (mul_le_mul_of_nonneg_left (hb m (by omega)) hC))
    (hj.trans (mul_le_mul_of_nonneg_left (hb n (by omega)) hD)))

theorem silent_sub (hu : silent t u p) (hv : silent t v p) :
    silent t (fun i => u i - v i) p := by
  obtain ⟨r,hr,h⟩ := hu
  obtain ⟨s,hs,h'⟩ := hv
  refine ⟨min r s,lt_min hr hs,fun φ hφ hc ht d => ?_⟩
  obtain ⟨C,hC⟩ := h φ hφ hc (ht.trans (Metric.ball_subset_ball (min_le_left _ _))) d
  obtain ⟨D,hD⟩ := h' φ hφ hc (ht.trans (Metric.ball_subset_ball (min_le_right _ _))) d
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with i hi hj
  intro ξ hξ
  rw [sample,inner_sub_right,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (hi ξ (Metric.ball_subset_ball (min_le_left _ _) hξ))
    (hj ξ (Metric.ball_subset_ball (min_le_right _ _) hξ)))

theorem silent_on {D : Set ℂ} (hd : IsOpen D) (hx : p.1 ∈ D)
    (hg : ∀ i, ∀ᵐ z ∂area, coordinates z ∈ D → u i z = 0) : silent t u p := by
  obtain ⟨r,hr,he⟩ := Metric.isOpen_iff.mp hd _ hx
  refine ⟨r,hr,fun φ _ _ hs d => ⟨0,Eventually.of_forall fun i ξ _ => ?_⟩⟩
  have hz : sample φ (t i) ξ (u i) = 0 := by
    rw [sample,L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hg i,embed_ae area (probe φ (t i) ξ)] with z h₁ h₂
    rw [h₂]
    by_cases h : φ (coordinates z) = 0
    · simp [probe,h]
    rw [h₁ (he (hs h)),inner_zero_right,Pi.zero_apply]
  rw [hz,norm_zero,zero_mul]

theorem wf_sub (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ≤ 1)
    (ha : StrictAnti t) (hl : Tendsto t atTop (𝓝 0)) (hL : Localization A)
    (hu : Moderate t u) (hv : Moderate t v) (hd : ‖p.1‖ < 4)
    (hp : p ∈ WF A t (fun i => u i - v i)) : p ∈ WF A t u ∨ p ∈ WF A t v := by
  by_contra! h
  exact (hL t ht ha hl _ (hu.sub hv ht hs) p hd).mpr (silent_sub
    ((hL t ht ha hl _ hu p hd).mp h.1)
    ((hL t ht ha hl _ hv p hd).mp h.2)) hp


#print axioms Moderate.sub
#print axioms silent_sub
#print axioms silent_on
#print axioms wf_sub
end Cone
end Helmholtz.Instability.P1HS

