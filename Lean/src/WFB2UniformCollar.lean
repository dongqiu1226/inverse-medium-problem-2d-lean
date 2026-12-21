import P1S5CollarFlat

/-! Lemma 5.5, lines 1678–1684. The boundary gap vanishes in a
neighborhood of every geometric diagonal point simultaneously for
every other medium with a minimizing family. No uniform lower bound
or joint dependence of those families on the perturbation is used. -/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Simple
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
open Helmholtz.Simple.OpticalComparison (speed length travel gap Minimizing Allowed point Joint)
variable {b s r : ℝ} {a d : Medium} {γ η : OpticalComparison.Rays}

theorem short_stays_outside (hb : 1 < b) {c : ℝ → Plane} (h : Allowed b s r c)
    (hl : length (speed a) c < b - 1) :
    ∀ u ∈ Icc (0:ℝ) 1, 1 ≤ ‖c u‖ := by
  intro u hu
  by_contra! hin
  have h0 : ‖c 0‖ = b := by rw [h.2.1,boundary_radius hb]
  have cross (v : ℝ) (hv : 0 ≤ v) (he : ‖c v‖ ≤ 1) :
      ∃ t ∈ Icc 0 v, ‖c t‖ = 1 :=
    intermediate_value_Icc' hv h.1.continuous.norm.continuousOn ⟨he,by rw [h0]; exact hb.le⟩
  let Z := {v | ‖c v‖ = 1}
  have hz : IsClosed Z := isClosed_eq h.1.continuous.norm continuous_const
  obtain ⟨v,hv,he⟩ := cross u hu.1 hin.le
  obtain ⟨t,⟨ht,ht'⟩,hmin⟩ := (isCompact_Icc.inter_right hz).exists_isLeast
    (show (Icc 0 u ∩ Z).Nonempty from ⟨v,hv,he⟩)
  change ‖c t‖ = 1 at ht'
  have hout (w : ℝ) (hw : w ∈ Icc 0 t) : 1 ≤ ‖c w‖ := by
    by_contra! hw'
    obtain ⟨p,hp,hp'⟩ := cross w hw.1 hw'.le
    have htp : t ≤ p := hmin ⟨⟨hp.1,hp.2.trans (hw.2.trans ht.2)⟩,hp'⟩
    rw [le_antisymm hw.2 (htp.trans hp.2),ht'] at hw'
    exact lt_irrefl _ hw'
  let G := fun v => speed a (c v) * ‖deriv c v‖
  have hder := (contDiff_one_iff_deriv.mp h.1).2
  have hG : Continuous G := (a.cont.sqrt.comp h.1.continuous).mul hder.norm
  have hn : ∀ v, 0 ≤ G v := fun v => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  apply hl.not_ge
  calc
    b - 1 = ‖c 0‖ - ‖c t‖ := by rw [h0,ht']
    _ ≤ ‖c 0 - c t‖ := norm_sub_norm_le _ _
    _ = ‖∫ v in (0:ℝ)..t, deriv c v‖ := by
      rw [norm_sub_rev,intervalIntegral.integral_deriv_eq_sub
        (fun v _ => h.1.differentiable (by norm_num) v) (hder.intervalIntegrable _ _)]
    _ ≤ ∫ v in (0:ℝ)..t, ‖deriv c v‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
    _ = ∫ v in (0:ℝ)..t, G v := by
      apply intervalIntegral.integral_congr
      intro w hw
      rw [uIcc_of_le ht.1] at hw
      simp only [G,speed,a.exterior _ (hout w hw),Real.sqrt_one,one_mul]
    _ ≤ length (speed a) c := intervalIntegral.integral_mono_interval le_rfl ht.1
      (ht.2.trans hu.2) (Eventually.of_forall hn) (hG.intervalIntegrable _ _)

theorem short_gap_zero (hb : 1 < b) (ha : Minimizing b a γ) (hd : Minimizing b d η)
    (hl : travel a γ s r < b - 1) : gap d a η γ s r = 0 := by
  have he (x : Plane) (hx : 1 ≤ ‖x‖) : d.n x = a.n x :=
    (d.exterior x hx).trans (a.exterior x hx).symm
  have h₁ := collar_le ha hd he (short_stays_outside hb (ha s r).1 hl)
  have h₂ := collar_le hd ha (fun x hx => (he x hx).symm)
    (short_stays_outside hb (hd s r).1 (h₁.trans_lt hl))
  exact sub_eq_zero.mpr (le_antisymm h₁ h₂)

theorem uniform_diagonal_gap (hb : 1 < b) (ha : Minimizing b a γ) (hj : Joint γ)
    (he : OpticalComparison.point b s = OpticalComparison.point b r) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (s,r), ∀ (d : Medium) (η : OpticalComparison.Rays),
      Minimizing b d η → gap d a η γ z.1 z.2 = 0 := by
  have hc : Allowed b s r (fun _ => OpticalComparison.point b s) := by
    refine ⟨contDiff_const,rfl,he,fun _ _ => ?_⟩
    simp [mem_closedBall,boundary_radius hb]
  have hl : travel a γ s r < b - 1 :=
    ((ha s r).2 _ hc).trans_lt (by simpa [length] using sub_pos.mpr hb)
  have ht : Continuous (Function.uncurry (travel a γ)) :=
    OpticalComparison.length_continuous hj a.cont.sqrt
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds hl)] with z hz
  exact fun _ _ hd => short_gap_zero hb ha hd hz

#print axioms short_stays_outside
#print axioms short_gap_zero
#print axioms uniform_diagonal_gap
end Helmholtz.Interfaces.RayForms
end
