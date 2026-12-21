import WFC2FinishEquation

/-! §6.3. Application of the full-space monotonicity estimate.
The right-hand side of the physical equation is k² f. We first test
all hypotheses on the whole plane and only then set t = k⁻¹. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff
namespace Helmholtz.Instability.P1HS.Cone.Source
open Helmholtz.Nontrapping (chart)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.Paper.SmoothRows (rawForced)
open Helmholtz.Concentration.LocalResolvent (radiates)
local notation "Pt" => Helmholtz.Data.Plane
set_option maxHeartbeats 2000000

/-- Graham, Pembery and Spence, arXiv:1801.08095, Theorem 2.5,
Condition 2.4 and Remark 2.21. Scalar L² consequence of (1.9) and
(1.10) on the whole plane, with A=I. Local elliptic regularity gives
the local H¹ interpretation for continuous distributional solutions
with L² forcing. The radius of the measurement disk is absent. -/
def PlaneEstimate : Prop :=
  ∀ k μ R : ℝ, 0 < k → 0 < μ → 0 < R → ∀ m : Pt → ℝ,
    ContDiff ℝ ∞ m → (∃ a D : ℝ, 0 < a ∧ ∀ x, a ≤ m x ∧ m x ≤ D) →
    (∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |m x - m y| ≤ L*‖x-y‖) →
    tsupport (fun x => m x - 1) ⊆ Metric.ball (0:Pt) R →
    (∀ x, μ ≤ m x + fderiv ℝ m x x) →
    ∀ F w : Pt → ℂ, MemLp F 2 volume → tsupport F ⊆ Metric.ball (0:Pt) R →
      Continuous w → radiates (1/k) w → rawForced k m w F →
      μ*k^2 * (∫ x in Metric.ball (0:Pt) R, ‖w x‖^2) ≤
        4 * (R^2 + μ⁻¹ * (R + 1/(2*k))^2) * (∫ x, ‖F x‖^2)

variable {m : Pt → ℝ} {R μ t : ℝ} {H : Radial.Profile} {B : ℂ → ℂ}

theorem positive_bounds (hc : Continuous m) (hp : ∀ x, 0 < m x)
    (he : ∀ x, 4 ≤ ‖x‖ → m x = 1) :
    ∃ a D : ℝ, 0 < a ∧ ∀ x, a ≤ m x ∧ m x ≤ D := by
  have hs := isCompact_closedBall (0:Pt) 4
  have hne : (Metric.closedBall (0:Pt) 4).Nonempty :=
    ⟨0,Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨p,_,hl⟩ := hs.exists_isMinOn hne hc.continuousOn
  obtain ⟨q,_,hu⟩ := hs.exists_isMaxOn hne hc.continuousOn
  refine ⟨min 1 (m p),max 1 (m q),lt_min one_pos (hp _),?_⟩
  intro x
  by_cases hx : x ∈ Metric.closedBall (0:Pt) 4
  · exact ⟨(min_le_right _ _).trans (hl hx),(hu hx).trans (le_max_right _ _)⟩
  rw [he x (le_of_not_ge (mt mem_closedBall_zero_iff.mpr hx))]
  exact ⟨min_le_left _ _,le_max_left _ _⟩

theorem plane_lipschitz (hd : ContDiff ℝ ∞ m) (he : ∀ x, 4 ≤ ‖x‖ → m x = 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |m x - m y| ≤ L*‖x-y‖ := by
  have hc : Continuous (fderiv ℝ m) := hd.continuous_fderiv (by simp)
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0:Pt) 4).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max L 0,le_max_right _ _,?_⟩
  intro x y
  rw [← Real.norm_eq_abs]
  apply (convex_univ : Convex ℝ (univ : Set Pt)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd.differentiable (by simp) z) _ (mem_univ y) (mem_univ x)
  intro z _
  rcases le_or_gt ‖z‖ 4 with hz|hz
  · exact (hL _ (mem_closedBall_zero_iff.mpr hz)).trans (le_max_left _ _)
  have hh : m =ᶠ[𝓝 z] fun _ => (1:ℝ) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with p hp
    exact he p hp.le
  rw [hh.fderiv_eq,fderiv_const_apply,norm_zero]
  exact le_max_right _ _

theorem medium_support (he : ∀ x, 4 ≤ ‖x‖ → m x = 1) (hR : 4 < R) :
    tsupport (fun x => m x - 1) ⊆ Metric.ball (0:Pt) R := by
  refine Subset.trans ?_ (Metric.closedBall_subset_ball hR)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  apply mem_closedBall_zero_iff.mpr
  exact le_of_not_gt fun h => hx (sub_eq_zero.mpr (he _ h.le))

theorem disk_energy_le {w : Pt → ℂ} {u : Waves area}
    (hR : 4 < R) (hw : Continuous w) (hu : ∀ᵐ x : Pt, ‖x‖ ≤ 4 → w x = extendPlane u x) :
    ‖u‖^2 ≤ ∫ x in Metric.ball (0:Pt) R, ‖w x‖^2 := by
  have hi : IntegrableOn (fun x => ‖w x‖^2) (Metric.ball (0:Pt) R) :=
    ((hw.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall (0:Pt) R)).mono_set Metric.ball_subset_closedBall
  rw [← plane_energy u]
  have hd : (∫ x : Pt, ‖extendPlane u x‖^2) =
      ∫ x in Metric.closedBall (0:Pt) 4, ‖w x‖^2 := by
    rw [← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rcases le_or_gt ‖x‖ 4 with h|h
    · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr h),hx h]
    rw [indicator_of_notMem (mt mem_closedBall_zero_iff.mp h.not_ge),extend_plane_zero u h]
    simp
  rw [hd]
  exact setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall (Metric.closedBall_subset_ball hR))

theorem monotone_volume (c : ClassicalFacts H) (hb : SameHankel B H) (gps : PlaneEstimate) :
    MonotoneSourceEstimate B := by
  intro t μ R ht _ hμ hR n hn hp he hrad f u hu
  let k := t⁻¹
  have hk : 0 < k := inv_pos.mpr ht
  have hk' : k⁻¹ = t := inv_inv _
  let m := n ∘ chart
  have hd : ContDiff ℝ ∞ m := hn.comp chart.toContinuousLinearMap.contDiff
  have hm : ∀ x, 4 ≤ ‖x‖ → m x = 1 := fun x hx => he _ (by rwa [chart.norm_map])
  have hmon (x : Pt) : μ ≤ m x + fderiv ℝ m x x := by
    have hx := ((hn.differentiable (by simp) (chart x)).hasFDerivAt.comp x
      chart.toContinuousLinearMap.hasFDerivAt).fderiv
    change μ ≤ n (chart x) + fderiv ℝ (n ∘ chart) x x
    rw [hx]
    exact hrad _
  rw [← hk'] at hu
  obtain ⟨w,hw,hr,hf,hwu⟩ := source_plane c hb hk hn.continuous he (f:=f) (u:=u) hu
  have h := gps k μ R hk hμ (by linarith) m hd
    (positive_bounds hd.continuous (fun x => hp _) hm) (plane_lipschitz hd hm)
    (medium_support hm hR) hmon _ w (weighted_mem k f)
    ((weighted_support k f).trans (Metric.closedBall_subset_ball hR)) hw hr hf
  have h₁ := (mul_le_mul_of_nonneg_left (disk_energy_le hR hw hwu)
      (show 0 ≤ μ*k^2 by positivity)).trans h
  rw [weighted_energy hk,show 1/(2*k) = t/2 by unfold k; field_simp] at h₁
  calc
    _ = t^4 * (μ*k^2*‖u‖^2) := by unfold k; field_simp
    _ ≤ t^4 * (4*(R^2+μ⁻¹*(R+t/2)^2)*(k^4*‖f‖^2)) :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by unfold k; field_simp

#print axioms monotone_volume
end Helmholtz.Instability.P1HS.Cone.Source
end
