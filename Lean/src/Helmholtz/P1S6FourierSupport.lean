import Helmholtz.P1S6Wavefront
import Helmholtz.P1S6FourierWindow

/-! Lemma 6.2, lines 2310–2332. Class C. Both localization in the source region and preservation of polynomial bounds are uniform for arbitrary modulation sequences. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone


variable (M : Model ℂ) {t N : ℕ → ℝ} {u : ℕ → Waves area} {x : ℂ × ℂ} {A : Op ℂ LocalOp}

theorem silent_outside (ht : ∀ i, 0 < t i) (hx : x.1 ∉ tsupport M.χ) :
    silent t (fun i => waveOp area coordinates M (N i) (u i)) x := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp
    ((isClosed_tsupport M.χ).isOpen_compl.mem_nhds hx)
  refine ⟨r,hr,fun φ _ _ hs d => ⟨0,Eventually.of_forall fun i ξ _ => ?_⟩⟩
  have hφ : φ * envelope M = 0 := by
    apply ContinuousMap.ext
    intro z
    change φ z * M.χ z = 0
    by_cases h : φ z = 0
    · rw [h,zero_mul]
    exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (he (hs h)))
  have hz (ζ : ℂ) : sample (0:C(ℂ,ℝ)) (t i) ζ (u i) = 0 := by
    have h : probe 0 (t i) ζ = 0 := by
      ext1 z
      simp [probe]
    simp [sample,h]
  have h := sample_shift M (ht i) (N i) ξ φ (u i)
  rw [hφ,hz,hz,add_zero] at h
  rw [(mul_eq_zero.mp h).resolve_left (by norm_num),norm_zero,zero_mul]

theorem wave_mod (N : ℕ → ℝ) (ht : ∀ i, 0 < t i) (hm : Moderate t u) :
    Moderate t (fun i => waveOp area coordinates M (N i) (u i)) := by
  obtain ⟨z,hz⟩ := M.sc.continuous.norm.exists_forall_ge_of_hasCompactSupport M.cc.norm
  refine hm.act (R:=fun i => waveOp area coordinates M (N i)) ht (d:=0) (norm_nonneg (M.χ z)) ?_
  intro i
  rw [pow_zero,inv_one,mul_one]
  apply pointwise_bound area _ (norm_nonneg _)
  intro y
  change ‖(M.Q (N i) (coordinates y):ℂ)‖ ≤ _
  rw [Complex.norm_real,Q,ripple,norm_mul,Real.norm_eq_abs (Real.cos _)]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans (hz _)

/-- Fixed-cutoff local Fourier characterization, Zworski §8.4, remark (iii)
following the definition of the semiclassical wavefront set. -/
def Localization (A : Op ℂ LocalOp) :=
  ∀ t : ℕ → ℝ, (∀ i, 0 < t i) → StrictAnti t → Tendsto t atTop (𝓝 0) →
  ∀ v : ℕ → Waves area, Moderate t v → ∀ p : ℂ × ℂ, ‖p.1‖ < 4 →
    (p ∉ WF A t v ↔ silent t v p)

theorem wave_front (ht : ∀ i, 0 < t i) (hs : StrictAnti t) (hl : Tendsto t atTop (𝓝 0))
    (hn : Tendsto (fun i => t i * N i) atTop (𝓝 0))
    (hw : Localization A) (hm : Moderate t u) (hd : ‖x.1‖ < 4)
    (hx : x ∈ WF A t (fun i => waveOp area coordinates M (N i) (u i))) :
    x.1 ∈ tsupport M.χ ∧ x ∈ WF A t u := by
  have h : ¬ silent t (fun i => waveOp area coordinates M (N i) (u i)) x :=
    fun hh => (hw t ht hs hl _ (wave_mod M N ht hm) x hd).mpr hh hx
  constructor
  · exact Classical.byContradiction fun hh => h (silent_outside M ht hh)
  exact Classical.byContradiction fun hh => h (clear_ripple M ht hn ((hw t ht hs hl u hm x hd).mp hh))


#print axioms silent_outside
#print axioms wave_mod
#print axioms Localization
#print axioms wave_front
end Cone
end Helmholtz.Instability.P1HS

