import HourFPairing

/-! §6.2. A detector produces a *bilinear* pairing, so opposite
momentum is used before applying the disjointness criterion. The
spatial partition and the order of its two multipliers are explicit. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits

variable {t : ℕ → ℝ} {u v : ℕ → Waves area} {K L : Set ℂ}

theorem spatial_plus (a b : C(ℂ,ℝ)) (u : Waves area) :
    spatial (a+b) u = spatial a u + spatial b u := by
  apply Lp.ext
  filter_upwards [pointwise_ae area (value (a+b)) u,pointwise_ae area (value a) u,
    pointwise_ae area (value b) u,Lp.coeFn_add (spatial a u) (spatial b u)] with z h₁ h₂ h₃ h₄
  rw [h₄,Pi.add_apply]
  unfold spatial
  rw [h₁,h₂,h₃]
  simp [value,add_mul]

theorem move_spatial (a : C(ℂ,ℝ)) (u v : Waves area) :
    bilinear (spatial a u) v = bilinear u (spatial a v) := by
  unfold bilinear
  apply integral_congr_ae
  filter_upwards [pointwise_ae area (value a) u,pointwise_ae area (value a) v] with z hz hw
  unfold spatial
  rw [hz,hw]
  ring

def CapturesPair (t : ℕ → ℝ) (u v : ℕ → Waves area) (K : Set ℂ) :=
  ∃ φ : C(ℂ,ℝ), ContDiff ℝ ∞ φ ∧ (∀ z ∈ K, φ z = 1) ∧
    ∀ χ : C(ℂ,ℝ), ContDiff ℝ ∞ χ →
      Negligible t (fun n => bilinear (spatial (φ*χ) (u n)) (v n))

theorem CapturesPair.union (ha : CapturesPair t u v K) (hb : CapturesPair t u v L) :
    CapturesPair t u v (K ∪ L) := by
  obtain ⟨a,ha,he,H⟩ := ha
  obtain ⟨b,hb,hf,G⟩ := hb
  refine ⟨a + b*(1-a),ha.add (hb.mul (contDiff_const.sub ha)),?_,?_⟩
  · intro z hz
    rcases hz with hz|hz
    · simp [he z hz]
    simp [hf z hz]
  intro χ hχ
  have hp := (H χ hχ).add (G ((1-a)*χ) ((contDiff_const.sub ha).mul hχ))
  simp only [add_mul,mul_assoc,spatial_plus,pair_add_left]
  exact hp

theorem cross_integral (ht : ∀ n, 0 < t n) {w : ℕ → ℂ → ℂ}
    (h : UniformRapid t freqBall w) :
    Negligible t (fun n => (normalization (t n):ℂ) *
      ∫ ξ in freqBall, (momCap ξ:ℂ) * w n (-ξ)) := by
  have hi : UniformRapid t freqBall (fun n ξ => (momCap ξ:ℂ) * w n (-ξ)) := by
    intro j
    obtain ⟨C,hC⟩ := h j
    refine ⟨C,?_⟩
    filter_upwards [hC] with n hn
    intro ξ hξ
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg momCap.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) momCap.le_one).trans
      (hn _ (by simpa [freqBall,Metric.mem_closedBall] using hξ))
  have hm : Moderate t (fun n => (normalization (t n):ℂ)) := by
    refine ⟨2,((2*π)^2)⁻¹,by positivity,Eventually.of_forall fun n => ?_⟩
    change ‖(normalization (t n) : ℂ)‖ ≤ normalization (t n)
    rw [Complex.norm_real, Real.norm_of_nonneg (by unfold normalization; positivity)]
  exact rapid_product ht hm (hi.integral (isCompact_closedBall _ _))
    (fun _ => (norm_mul _ _).le)

theorem wavefront_cut {A : Op ℂ LocalOp} (ht : ∀ n, 0 < t n)
    (ha : StrictAnti t) (hz : Tendsto t atTop (𝓝 0)) (loc : Localization A)
    (hu : Moderate t u) (hv : Moderate t v) {D : Set ℂ} (ho : IsOpen D)
    (he : ∀ n, ∀ᵐ z ∂area, coordinates z ∈ D → u n z = v n z)
    {x : ℂ × ℂ} (hd : ‖x.1‖ < 4) (hx : x.1 ∈ D)
    (hw : x ∈ WF A t v) : x ∈ WF A t u := by
  by_contra hn
  have hdiff : silent t (fun n => u n - v n) x := by
    apply silent_on ho hx
    intro n
    filter_upwards [he n,Lp.coeFn_sub (u n) (v n)] with z he hsub
    intro hD
    rw [hsub,Pi.sub_apply,he hD,sub_self]
  have hq := silent_sub ((loc _ ht ha hz _ hu _ hd).mp hn) hdiff
  simp only [sub_sub_cancel] at hq
  exact (loc _ ht ha hz _ hv _ hd).mpr hq hw

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
