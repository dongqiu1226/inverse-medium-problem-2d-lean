import WFC1FinishGain

/-! The symbol equals one on a neighbourhood of every frequency used
in the IMS step. Its compact momentum support gives a separate fixed
radius for observing only the high tail. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits

def broadBand : Slice ℂ := fun y => diskCap y.1 * diskCap y.2

theorem broad_smooth : ContDiff ℝ ∞ broadBand :=
  (diskCap.contDiff.comp contDiff_fst).mul (diskCap.contDiff.comp contDiff_snd)

theorem broad_compact : HasCompactSupport broadBand := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0:ℂ) 5).prod (isCompact_closedBall (0:ℂ) 5))
  intro y hy
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp (show diskCap y.1 * diskCap y.2 ≠ 0 from hy)
  change dist y.1 0 ≤ 5 ∧ dist y.2 0 ≤ 5
  exact ⟨le_of_not_gt fun h => h₁ (diskCap.zero_of_le_dist h.le),
    le_of_not_gt fun h => h₂ (diskCap.zero_of_le_dist h.le)⟩

theorem broad_one {x : ℂ × ℂ} (hx : ‖x.1‖ < 4) (hξ : ‖x.2‖ ≤ 2) :
    ∀ᶠ y in 𝓝 x, broadBand y = 1 := by
  filter_upwards [continuous_fst.norm.continuousAt.eventually (Iio_mem_nhds hx),
    continuous_snd.norm.continuousAt.eventually
      (Iio_mem_nhds (by linarith : ‖x.2‖ < 4))] with y hy hy'
  have h₁ : ‖y.1‖ < 4 := hy
  have h₂ : ‖y.2‖ < 4 := hy'
  rw [broadBand,diskCap.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right];exact h₁.le),diskCap.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right];exact h₂.le),one_mul]

theorem broad_brackets {x : ℂ × ℂ} {M : Model ℂ} (hx : ∀ᶠ y in 𝓝 x, broadBand y = 1) :
    ZeroBrackets M broadBand x := by
  have h₁ : (fun z => broadBand (z,x.2)) =ᶠ[𝓝 x.1] fun _ => 1 :=
    (show Tendsto (fun z : ℂ => (z,x.2)) (𝓝 x.1) (𝓝 x) from
      tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hx
  have h₂ : (fun ξ => broadBand (x.1,ξ)) =ᶠ[𝓝 x.2] fun _ => 1 :=
    (show Tendsto (fun ξ : ℂ => (x.1,ξ)) (𝓝 x.2) (𝓝 x) from
      tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hx
  constructor
  · intro i
    rw [partial_congr _ h₁]
    simp [partials]
  intro is hn
  rw [partial_congr _ h₂]
  cases is with
  | nil => exact (hn rfl).elim
  | cons i is =>
    have hI : Invariant (fun _ => 1) i := fun _ _ => rfl
    rw [hI.vanish (is:=i::is) (by simp),Pi.zero_apply,mul_zero]

theorem broad_support {x : ℂ × ℂ} (h : x ∈ tsupport broadBand) : ‖x.2‖ ≤ 5 := by
  have hh : tsupport broadBand ⊆ {y | ‖y.2‖ ≤ (5:ℝ)} := by
    apply closure_minimal _ (isClosed_le continuous_snd.norm continuous_const)
    intro y hy
    change ‖y.2‖ ≤ 5
    by_contra he
    have he' : 5 < ‖y.2‖ := lt_of_not_ge he
    exact hy (by rw [broadBand,diskCap.zero_of_le_dist
      (show diskCap.rOut ≤ dist y.2 0 by rw [dist_zero_right];exact he'.le),mul_zero])
  exact hh h

variable {A : Op ℂ LocalOp} {M : Model ℂ} {t : ℕ → ℝ} {u : ℕ → Waves area} {G : Set ℂ}

set_option maxHeartbeats 1400000 in
theorem discard_high (bg : M.Background) (zero : ZeroEstimate A) (loc : Localization A)
    (reg : InteriorRegularity) (green : GreenTesting) (W : WeylLocal A)
    (ht : ∀ n, 0 < t n) (ha : StrictAnti t) (hz : Tendsto t atTop (𝓝 0))
    (ho : IsOpen G) (hd : closure G ⊆ Metric.ball (0:ℂ) 4) (hu : Quasimode M G t u)
    {z : ℂ} (h : z ∈ G) : Quiet t (fun n => u n - applySymbol A t broadBand u n) z := by
  let v := applySymbol A t broadBand u
  have h4 {x} (hx : x ∈ G) : ‖x‖ < 4 := by
    simpa [Metric.mem_ball] using hd (subset_closure hx)
  have hv : Moderate t v := cutoff_growth zero ht hz hu.1 broad_smooth broad_compact
  have hb (x : ℂ × ℂ) (hx : x.1 ∈ G) (hh : M.Char x) :
      ∀ᶠ y in 𝓝 x, ZeroBrackets M broadBand y := by
    have hy : ‖x.2‖ ≤ 2 := by
      unfold Model.Char at hh
      nlinarith [(bg.range x.1).2]
    exact (eventually_eventually_nhds.mpr (broad_one (h4 hx) hy)).mono
      (fun _ h' => broad_brackets h')
  obtain ⟨f,_,hf,hv'⟩ := W.zero_expansion M G bg ho hd t ht ha hz u hu _
    broad_smooth broad_compact hb
  obtain ⟨hm,g,_,hg,he⟩ := hu
  have hsub (n : ℕ) : Weak insertTest (freeDifferential (t n)) (baseOp area coordinates M)
      (u n - v n) (g n - f n) := by
    intro φ
    rw [inner_sub_right,inner_sub_right,he n φ,hv' n φ]
  have hmod := eventual_sub ht hz hm hv
  refine forced_gain M bg ht hz hmod hsub reg green disk_gradient ho hd h (hg.sub hf) ?_
  refine uniform_window ht ha hz loc hmod (h4 h) (isCompact_closedBall _ _) ?_
  intro ξ hξ
  exact W.complement t ht ha hz u hm _ broad_smooth broad_compact (z,ξ) (h4 h)
    (broad_one (h4 h) (by simpa [freqBall,Metric.mem_closedBall] using hξ))

#print axioms discard_high
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
