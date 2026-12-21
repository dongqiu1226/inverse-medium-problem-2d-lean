import WFC1FinishBrackets
import WFC1FinishDecay
import WFC1FinishDilation

/-! Local residuals, using one wavefront convention for both signs
of the horizontal cone and the complementary low-pass detector. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits

variable {M : Model ℂ} {A : Op ℂ LocalOp} {q : Slice ℂ} {t : ℕ → ℝ}
    {u v : ℕ → Waves area} {D : Set ℂ} {x : ℂ × ℂ}

theorem quiet_point (ho : IsOpen D) (hx : x.1 ∈ D) (hu : RapidOn D t u) :
    silent t u x := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho _ hx
  refine ⟨r/2,half_pos hr,?_⟩
  intro φ hφ hc hs d
  have hh : tsupport φ ⊆ D := (closure_minimal (hs.trans Metric.ball_subset_closedBall)
    Metric.isClosed_closedBall).trans ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hb)
  obtain ⟨C,hC⟩ := hu φ hφ hc hh d
  refine ⟨‖embed area (value 1)‖*C,?_⟩
  filter_upwards [hC] with n hn
  intro ξ _
  rw [← sample_spatial,mul_assoc]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (probe_norm 1 _ _) hn
    (norm_nonneg _) (norm_nonneg _))

theorem quiet_absent (ht : ∀ i, 0 < t i) (ha : StrictAnti t) (hz : Tendsto t atTop (𝓝 0))
    (loc : Localization A) (ho : IsOpen D) (hd : D ⊆ Metric.ball (0:ℂ) 4)
    (hu : Moderate t u) (h : RapidOn D t u) (hx : x.1 ∈ D) : x ∉ WF A t u := by
  have h4 : ‖x.1‖ < 4 := by simpa [Metric.mem_ball] using hd hx
  exact (loc t ht ha hz u hu x h4).mpr (quiet_point ho hx h)

theorem cutoff_growth (hz₀ : ZeroEstimate A) (ht : ∀ i, 0 < t i)
    (hz : Tendsto t atTop (𝓝 0)) (hu : Moderate t u) (hq : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) : Moderate t (applySymbol A t q u) := by
  obtain ⟨j,C,hC,h⟩ := hu
  obtain ⟨L,hL⟩ := hz₀ _ ht hz (fun _ => q) (fixed hq hc)
  refine ⟨j,|L| * C,by positivity,?_⟩
  filter_upwards [h,hL] with n hn hm
  rw [mul_assoc]
  exact ((realOp A (t n) q).le_opNorm _).trans
    (mul_le_mul (hm.trans (le_abs_self _)) hn (norm_nonneg _) (abs_nonneg _))

theorem eventual_sub (ht : ∀ i, 0 < t i) (hz : Tendsto t atTop (𝓝 0))
    (hu : Moderate t u) (hv : Moderate t v) : Moderate t (fun i => u i-v i) := by
  obtain ⟨j,C,hC,h⟩ := hu
  obtain ⟨k,B,hB,g⟩ := hv
  refine ⟨j+k,C+B,add_nonneg hC hB,?_⟩
  filter_upwards [h,g,hz.eventually (gt_mem_nhds zero_lt_one)] with n hn hm hs
  have hp := ht n
  have hb (l : ℕ) (hl : l ≤ j+k) : (t n ^ l)⁻¹ ≤ (t n^(j+k))⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_of_le_one hp.le hs.le hl)
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (hn.trans (mul_le_mul_of_nonneg_left (hb j (by omega)) hC))
    (hm.trans (mul_le_mul_of_nonneg_left (hb k (by omega)) hB)))

theorem graph_cut (w : UncutPairing A) (reg : OffWindow.CutRegular A)
    (bg : M.Background) (ht : ∀ i, 0 < t i) (hz : Tendsto t atTop (𝓝 0))
    (hu : Moderate t u) (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    ∃ f : ℕ → Waves area, Moderate t f ∧
      ∀ n, OffWindow.Graph M (t n) (applySymbol A t q u n) (f n) := by
  choose f hf using fun n => OffWindow.graph_everywhere w reg bg (ht n) hq hc (u n)
  refine ⟨f,?_,hf⟩
  obtain ⟨C,hC,H⟩ := reg M bg q hq hc
  obtain ⟨j,B,hB,h⟩ := hu
  refine ⟨j,C*B,mul_nonneg hC hB,?_⟩
  filter_upwards [h,hz.eventually (gt_mem_nhds zero_lt_one)] with n hn hs
  obtain ⟨g,hg,hb⟩ := H _ (ht n) hs.le (u n)
  have he : f n = g := test_eq test_dense (fun i => (hf n i).symm.trans (hg i))
  rw [he,mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_left hn hC)

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
