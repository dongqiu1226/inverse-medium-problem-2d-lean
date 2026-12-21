import WFC1FinishPair

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open Helmholtz.Instability.Sphere

/-! Globalize the local pairing by multiplication, without requiring
positivity of the patch envelope. -/

variable {N k : ℕ → ℝ} {A : Op ℂ LocalOp} {u v : ℕ → Waves area}
    {x : ℂ} {K : Set ℂ} {r p i : ℕ} {h : LensData r p} {F : ℝ → DiskOp} {δ : ℝ}
    {lee : LeeFlow (Phase ℂ)} {B : ℂ → ℂ} {rev : Bool}

theorem captures_near (o : Optics F A lee B) (W : WeylLocal A) (P : PairingTheory A)
    (d : Mesh N k) (hu : Quasimode (medium h) (channelSet h) (scale k) u) (hv : Moderate (scale k) v)
    (hh : ∀ y ∈ WF A (scale k) u, y.1 ∈ channelSet h → ‖y.2‖ ≤ 1)
    (hx : x ∈ channelSet h) (hw : PairWindow (scale k) u v x freqBall) :
    ∃ U ∈ 𝓝 x, CapturesPair (scale k) u v U := by
  obtain ⟨r,hr,H⟩ := hw
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhds_iff.mp ((plateau_open h).mem_nhds hx)
  let a := min r s
  have ha : 0 < a := lt_min hr hs
  obtain ⟨ψ,hψ,hψ',hψs,he⟩ := bigger_bump (half_pos ha) (half_lt_self ha) x
  obtain ⟨φ,hφ,hφ',hφs,he'⟩ := bigger_bump (half_pos (half_pos ha))
    (half_lt_self (half_pos ha)) x
  have hs₁ : tsupport ψ ⊆ Metric.ball x r := hψs.trans
    (Metric.closedBall_subset_ball (by linarith [show a ≤ r from min_le_left _ _]))
  have hs₂ : tsupport φ ⊆ Metric.closedBall x (a/2) :=
    hφs.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hh₁ : tsupport ψ ⊆ channelSet h := hψs.trans ((Metric.closedBall_subset_ball
    (by linarith [show a ≤ s from min_le_right _ _] : (a/2+a)/2 < s)).trans hs')
  have hU : Metric.ball x (a/2) ⊆ channelSet h :=
    (Metric.ball_subset_ball ((half_le_self ha.le).trans (min_le_right _ _))).trans hs'
  have hφU : tsupport φ ⊆ Metric.ball x (a/2) := hφs.trans
    (Metric.closedBall_subset_ball (by linarith))
  have hh₂ : tsupport φ ⊆ Metric.ball x r := hs₂.trans
    (Metric.closedBall_subset_ball (by linarith [show a ≤ r from min_le_left _ _]))
  refine ⟨Metric.closedBall x (a/2/2),Metric.closedBall_mem_nhds _
    (half_pos (half_pos ha)),φ,hφ,he',?_⟩
  intro χ hχ
  have ht : tsupport (φ*χ : C(ℂ,ℝ)) ⊆ tsupport φ :=
    tsupport_mul_subset_left (f:=(φ : ℂ → ℝ)) (g:=(χ : ℂ → ℝ))
  have hd' : ContDiff ℝ ∞ (φ*χ : C(ℂ,ℝ)) := hφ.mul hχ
  have hc' : HasCompactSupport (φ*χ : C(ℂ,ℝ)) := hφ'.mul_right
  refine rapid_pair_local o W P d hu hv hh Metric.isOpen_ball hU hψ hh₁
    (fun z hz => he z (Metric.ball_subset_closedBall hz)) hd' hc' (ht.trans hφU) ?_
  exact H _ _ hψ hd' hψ' hc' (fun _ hz => hs₁ (subset_tsupport _ hz))
    (fun _ hz => hh₂ (ht (subset_tsupport _ hz)))

theorem disjoint_pair (o : Optics F A lee B) (W : WeylLocal A) (P : PairingTheory A)
    (d : Mesh N k) (hu : Quasimode (medium h) (channelSet h) (scale k) u) (hv : Moderate (scale k) v)
    (hh : ∀ y ∈ WF A (scale k) u, y.1 ∈ channelSet h → ‖y.2‖ ≤ 1)
    (hc : IsCompact K) (hs : K ⊆ channelSet h)
    (hz : ∀ n, ∀ᵐ z ∂area, coordinates z ∉ K → v n z = 0)
    (hgap : ∀ y ∈ WF A (scale k) v, y.1 ∈ K → reverseP y ∉ WF A (scale k) u) :
    Negligible (scale k) (fun n => bilinear (u n) (v n)) := by
  have hcov : CapturesPair (scale k) u v K := by
    refine hc.induction_on (p:=CapturesPair (scale k) u v) ?_ ?_ ?_ ?_
    · refine ⟨0,contDiff_const,fun _ h => False.elim h,?_⟩
      intro φ _ j
      refine ⟨0,Eventually.of_forall fun n => ?_⟩
      have he : spatial 0 (u n) = 0 := by
        apply Lp.ext
        filter_upwards [pointwise_ae area (value 0) (u n),Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=area)]
          with z hz hz'
        rw [spatial,hz,hz']
        simp [value]
      have hzero : bilinear 0 (v n) = 0 := by
        unfold bilinear
        apply integral_eq_zero_of_ae
        filter_upwards [Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=area)] with z hz
        simp only [hz, Pi.zero_apply, zero_mul]
      simp [he,hzero]
    · rintro U V ht ⟨φ,hφ,he,H⟩
      exact ⟨φ,hφ,fun z hz => he z (ht hz),H⟩
    · exact fun _ _ h h' => h.union h'
    intro x hx
    have hhx : ‖x‖ < 4 := by linarith [compact_axis h (hs hx)]
    have hw := pair_window d o.loc hu.1 hv hhx (isCompact_closedBall (0:ℂ) 2)
      (fun ξ hξ => hgap (x,ξ) hξ hx)
    obtain ⟨U,hU,H⟩ := captures_near o W P d hu hv hh (hs hx) hw
    exact ⟨U,mem_nhdsWithin_of_mem_nhds hU,H⟩
  obtain ⟨φ,_,he,H⟩ := hcov
  have he' (n : ℕ) : bilinear (spatial φ (u n)) (v n) = bilinear (u n) (v n) := by
    unfold bilinear
    apply integral_congr_ae
    filter_upwards [pointwise_ae area (value φ) (u n),hz n] with z h₁ h₂
    rw [spatial,h₁]
    by_cases h : coordinates z ∈ K
    · simp [value,he _ h]
    simp [h₂ h]
  simpa only [mul_one,he'] using H 1 contDiff_const

theorem detector_pair (o : Optics F A lee B) (W : WeylLocal A) (P : PairingTheory A)
    (d : Mesh N k) (m : Margin h δ) (θ : ℕ → Angle)
    (hi : i < 2^r) (S : Source h A (scale k) rev (1-2*δ) i v) :
    Negligible (scale k) (fun n => bilinear
      (totalSeq h F k θ n - directedSeq h F A (wider δ) (!rev) k θ n) (v n)) := by
  have hU := raw_quasi h o d θ
  obtain ⟨hV,hR⟩ := projected_quasi o W d (m.detector rev) θ
  refine disjoint_pair o W P d
    (hU.sub hV d) S.bound ?_ (port_compact h hi) ?_ ?_ ?_
  · intro y hy hz
    have hh := compact_axis h hz
    have h₄ : ‖y.1‖ < 4 := by linarith
    rcases wf_sub d.pos d.upper d.anti d.zero o.loc hU.1 hV.1 h₄ hy with hw|hw
    · obtain ⟨hm,he⟩ := raw_field h o d θ
      have hf := o.principle (medium h) (fun z => by linarith [((disk_margin h).1.range z).1])
        _ d.pos d.anti d.zero _ _ hm (mod_const _ (0:Waves area)) he
      exact characteristic_size (hf y hw h₄ (zero_wf d.pos d.anti d.zero o.loc h₄)).1
    exact characteristic_size (hR y hw hh hz).1
  · exact fun _ hz => tube_plateau h (port_tube h hi hz)
  · exact fun n => (S.support n).mono fun _ hx hz => hx (fun hp => hz (patch_port h i hp))
  exact fun _ hw hz => S.detector_gap o W d m θ hz hi hw

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
