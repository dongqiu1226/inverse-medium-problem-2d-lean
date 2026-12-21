import WFC1FinishSamples
import HourCInfinity

/-! Remove the large-momentum remainder before converting to spatial
L². Each fixed spatial test first supplies a radius for its high tail.
This radius remains fixed while the order of decay increases. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
variable {t : ℕ → ℝ} {u : ℕ → Waves area} {U : Set ℂ} {A : Op ℂ LocalOp}

def massWeight (ξ : ℂ) := ((1+‖ξ‖)^4)⁻¹

theorem weight_summable : Integrable massWeight volume := by
  have h : (Module.finrank ℝ ℂ : ℝ) < ((4:ℕ):ℝ) := by
    norm_num [Complex.finrank_real_complex]
  refine (integrable_one_add_norm (μ:=volume) h).congr (Eventually.of_forall fun ξ => ?_)
  change (1+‖ξ‖)^(-((4:ℕ):ℝ)) = massWeight ξ
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast]
  rfl

theorem weighted_mass {h C : ℝ} (hh : 0 < h) (hc : 0 ≤ C)
    (φ : C(ℂ,ℝ)) (v : Waves area)
    (he : ∀ ξ, ‖sample φ h ξ v‖ * (1+‖ξ‖)^2 ≤ C) :
    ‖spatial φ v‖ ≤ Real.sqrt (∫ ξ, massWeight ξ)*C/(2*π*h) := by
  obtain ⟨hi,hp⟩ := local_power φ hh v
  have hp' (ξ : ℂ) : power φ h v ξ ≤ C^2 * massWeight ξ := by
    rw [power,massWeight,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    have hh' := pow_le_pow_left₀ (by positivity) (he ξ) 2
    rwa [mul_pow,← pow_mul,show (2:ℕ)*2 = 4 by rfl] at hh'
  have him := integral_mono hi (weight_summable.const_mul (C^2)) hp'
  rw [hp,integral_const_mul] at him
  have hnon : 0 ≤ ∫ ξ, massWeight ξ :=
    integral_nonneg fun ξ => by unfold massWeight; positivity
  rw [le_div_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow,Real.sq_sqrt hnon]
  nlinarith only [him]

theorem rapid_of_tail (ht : ∀ n, 0 < t n) (ha : StrictAnti t)
    (hz : Tendsto t atTop (𝓝 0)) (loc : Localization A) (hu : Moderate t u)
    (hd : U ⊆ Metric.ball (0:ℂ) 4) (tail : OffWindow.Tail t u)
    (hw : ∀ x ∈ WF A t u, x.1 ∉ U) : RapidOn U t u := by
  intro φ hφ hc hs d
  obtain ⟨R,H⟩ := tail φ hφ hc (hs.trans hd)
  let L := max R 0
  have hL : 0 ≤ L := le_max_right _ _
  have hR : R ≤ L := le_max_left _ _
  obtain ⟨C,hC⟩ := compact_samples ht ha hz loc hu (isCompact_closedBall (0:ℂ) L)
    φ hφ hc (hs.trans hd) (fun z h ξ _ hx => hw (z,ξ) hx (hs h)) (d+1)
  obtain ⟨D,hD⟩ := H (d+2)
  let B := max (|C| * (1+L)^2) |D|
  have hB : 0 ≤ B := (abs_nonneg D).trans (le_max_right _ _)
  refine ⟨Real.sqrt (∫ ξ, massWeight ξ) * B / (2*π),?_⟩
  filter_upwards [hC,hD,hz.eventually (gt_mem_nhds zero_lt_one)] with n hc' hd' hn
  have hp := ht n
  have hn' : t n ≤ 1 := hn.le
  refine (weighted_mass hp (show 0 ≤ B*t n^(d+1) by positivity) φ (u n) ?_).trans_eq ?_
  · intro ξ
    rcases le_total ‖ξ‖ L with h|h
    · have hh : ξ ∈ Metric.closedBall (0:ℂ) L := by simpa [Metric.mem_closedBall] using h
      calc
        _ ≤ |C| * t n^(d+1) * (1+L)^2 :=
          mul_le_mul ((hc' ξ hh).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
            (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity) (by positivity)
        _ = |C| * (1+L)^2 * t n^(d+1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    calc
      _ ≤ ‖sample φ (t n) ξ (u n)‖ * (1+‖ξ‖)^(d+2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀
          (le_add_of_nonneg_right (norm_nonneg _)) (by omega)) (norm_nonneg _)
      _ ≤ D*t n^(d+2) := hd' ξ (hR.trans h)
      _ ≤ B*t n^(d+1) := mul_le_mul ((le_abs_self _).trans (le_max_right _ _))
        (pow_le_pow_of_le_one hp.le hn' (by omega)) (by positivity) hB
  rw [pow_succ]
  field_simp <;> ring

#print axioms rapid_of_tail
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
