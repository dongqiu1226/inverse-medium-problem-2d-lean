import WFC1FinishPairUnion
import WFC2NextGradient

/-! Uniform Fourier bounds over the whole compact support of a fixed
spatial cutoff. The momentum radius can be chosen *after* that cutoff. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
variable {t : ℕ → ℝ} {u : ℕ → Waves area} {K L V : Set ℂ} {A : Op ℂ LocalOp}

theorem sample_plus (φ ψ : C(ℂ,ℝ)) (h : ℝ) (ξ : ℂ) (v : Waves area) :
    sample (φ+ψ) h ξ v = sample φ h ξ v + sample ψ h ξ v := by
  have he : probe (φ+ψ) h ξ = probe φ h ξ + probe ψ h ξ := by
    ext1 x
    simp [probe,add_mul]
  rw [sample,he,map_add,inner_add_left]
  rfl

def CapturesSamples (t : ℕ → ℝ) (u : ℕ → Waves area) (V K : Set ℂ) :=
  ∃ ψ : C(ℂ,ℝ), ContDiff ℝ ∞ ψ ∧ (∀ x ∈ K, ψ x = 1) ∧
    ∀ φ : C(ℂ,ℝ), ContDiff ℝ ∞ φ →
      UniformRapid t V (fun n ξ => sample (ψ*φ) (t n) ξ (u n))

theorem CapturesSamples.union (hf : CapturesSamples t u V K) (hg : CapturesSamples t u V L) :
    CapturesSamples t u V (K ∪ L) := by
  obtain ⟨a,ha,he,H⟩ := hf
  obtain ⟨b,hb,hf,G⟩ := hg
  refine ⟨a+b*(1-a),ha.add (hb.mul (contDiff_const.sub ha)),?_,?_⟩
  · intro z hz
    rcases hz with hz|hz
    · simp [he z hz]
    simp [hf z hz]
  intro φ hp j
  obtain ⟨C,hC⟩ := H φ hp j
  obtain ⟨D,hD⟩ := G ((1-a)*φ) ((contDiff_const.sub ha).mul hp) j
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with n hc hd
  intro ξ hξ
  rw [add_mul,add_mul,mul_assoc b,sample_plus]
  exact (norm_add_le _ _).trans (add_le_add (hc _ hξ) (hd _ hξ))

theorem compact_samples (ht : ∀ n, 0 < t n) (ha : StrictAnti t)
    (hz : Tendsto t atTop (𝓝 0)) (loc : Localization A) (hu : Moderate t u)
    (hc : IsCompact V) (φ : C(ℂ,ℝ)) (hφ : ContDiff ℝ ∞ φ) (hp : HasCompactSupport φ)
    (hd : tsupport φ ⊆ Metric.ball (0:ℂ) 4)
    (hw : ∀ z ∈ tsupport φ, ∀ ξ ∈ V, (z,ξ) ∉ WF A t u) :
    UniformRapid t V (fun n ξ => sample φ (t n) ξ (u n)) := by
  have hold : CapturesSamples t u V (tsupport φ) := by
    refine hp.isCompact.induction_on (p:=CapturesSamples t u V) ?_ ?_ ?_ ?_
    · refine ⟨0,contDiff_const,fun _ h => False.elim h,?_⟩
      intro ψ _ j
      refine ⟨0,Eventually.of_forall fun n ξ _ => ?_⟩
      have he : probe 0 (t n) ξ = 0 := by
        ext1 z
        simp [probe]
      simp [sample,he]
    · rintro W Z h ⟨ψ,hψ,hχ,H⟩
      exact ⟨ψ,hψ,fun x hx => hχ x (h hx),H⟩
    · exact fun _ _ => CapturesSamples.union
    intro z hz'
    have h4 : ‖z‖ < 4 := by simpa [Metric.mem_ball] using hd hz'
    obtain ⟨r,hr,H⟩ := uniform_window ht ha hz loc hu h4 hc (hw z hz')
    obtain ⟨ψ,hψ,hψ',hs,he⟩ := bigger_bump (half_pos hr) (half_lt_self hr) z
    refine ⟨Metric.closedBall z (r/2),
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _ (half_pos hr)),ψ,hψ,he,?_⟩
    intro χ hχ
    refine H (ψ*χ) (hψ.mul hχ) hψ'.mul_right ?_
    intro y hy
    have hy' : ψ y ≠ 0 := fun hh => hy (by simp [hh])
    exact Metric.closedBall_subset_ball (by linarith : (r/2+r)/2 < r)
      (hs (subset_tsupport _ hy'))
  obtain ⟨ψ,_,he,H⟩ := hold
  have heq : ψ * φ = φ := by
    ext1 z
    by_cases h : φ z = 0
    · simp [h]
    simp [he z (subset_tsupport _ h)]
  simpa only [heq] using H φ hφ

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
