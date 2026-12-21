import HourFShear

/-! The ordinary kernel formula is already forced by the uncut
Wigner convention in §6.3. The compact test identity is transported
to disk coordinates on both variables and then extended by density. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace

variable {a : Slice ℂ} {A : Op ℂ LocalOp} {t : ℝ}

theorem smooth_sequence (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a) :
    SymbolSequence (fun _ => 1) (fun _ => a) := by
  refine ⟨fun _ => ha,?_⟩
  intro n
  obtain ⟨C,_,hc⟩ := compact_diff ha hk n
  exact ⟨C,fun _ x => by simpa only [mul_one] using hc n le_rfl x⟩

theorem disk_restrict_integral {F : ℂ → ℂ} (hf : ∀ z, 4 < ‖z‖ → F z = 0) :
    (∫ z, F z) = ∫ x, F (coordinates x) ∂area := by
  have hz : ∀ z ∉ Metric.closedBall (0:ℂ) 4, F z = 0 :=
    fun z h => hf z (by simpa [Metric.mem_closedBall] using h)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,← coord_area,
    coord_embed.measurableEmbedding.integral_map]

theorem wigner_test_disk (w : UncutPairing A) (ht : 0 < t) (ha : ContDiff ℝ ∞ a)
    (hk : HasCompactSupport a) (f g : CompactTest) :
    inner ℂ (insertTest f) (realOp A t a (insertTest g)) =
      ∫ x, ∫ y, conj (f.val (coordinates x)) *
        (weylKernel t a (coordinates x) (coordinates y) * g.val (coordinates y)) ∂area ∂area := by
  let F := fun x y : ℂ => conj (f.val x) * (weylKernel t a x y * g.val y)
  have hc : Continuous (Function.uncurry F) :=
    (f.val.continuous.comp continuous_fst).star.mul
      ((weyl_continuous ha.continuous hk t).mul (g.val.continuous.comp continuous_snd))
  have hF : HasCompactSupport (Function.uncurry F) := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0:ℂ) 4).prod (isCompact_closedBall (0:ℂ) 4))
    rintro ⟨x,y⟩ h
    change F x y ≠ 0 at h
    constructor
    · rw [Metric.mem_closedBall,dist_zero_right]
      by_contra! hn
      exact h (by simp [F,f.property.2 x hn])
    · rw [Metric.mem_closedBall,dist_zero_right]
      by_contra! hn
      exact h (by simp [F,g.property.2 y hn])
  rw [w t ht a (smooth_sequence ha hk),← integral_smul]
  trans ∫ x, ∫ y, F x y
  · rw [← shear F hc hF]
    apply integral_congr_ae
    filter_upwards with z
    rw [wigner_atom ha.continuous hk,← integral_smul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [F,weylKernel,window,Complex.real_smul,
      show ((2*π*t:ℝ)^2)⁻¹ = ((2*π:ℝ)^2)⁻¹ * (t^2)⁻¹ by rw [mul_pow,mul_inv]]
    ring
  have hz (x : ℂ) (hx : 4 < ‖x‖) : (∫ y, F x y) = 0 := by
    simp [F,f.property.2 x hx]
  rw [disk_restrict_integral hz]
  apply integral_congr_ae
  filter_upwards with x
  exact disk_restrict_integral (F:=F (coordinates x))
    (fun y hy => by simp [F,g.property.2 y hy])

set_option maxHeartbeats 1000000 in
theorem pairing_of_uncut (w : UncutPairing A) : PairingTheory A := by
  intro s hs a ha hk u
  have hc : Continuous (fun z : Disk × Disk =>
      weylKernel s a (coordinates z.1) (coordinates z.2)) :=
    (weyl_continuous ha.continuous hk s).comp
      ((coordinates.continuous.comp continuous_fst).prodMk (coordinates.continuous.comp continuous_snd))
  let T := (⟨_,hc⟩ : C(Disk × Disk,ℂ)).curry
  let R := herglotz area (row area T)
  have hR (v : Waves area) : ∀ᵐ x ∂area,
      R v x = ∫ y, weylKernel s a (coordinates x) (coordinates y) * v y ∂area := by
    filter_upwards [embed_ae area (Helmholtz.Instability.P1HS.response area T v)] with x hx
    exact hx.trans (Helmholtz.Instability.P1HS.response_eq area T v x)
  have hr : Represents area R (fun x y => weylKernel s a (coordinates x) (coordinates y)) := by
    intro v
    filter_upwards [hR (embed area v)] with x hx
    refine hx.trans (integral_congr_ae ?_)
    filter_upwards [embed_ae area v] with y hy
    rw [hy]
  have he : realOp A s a = R := by
    apply ContinuousLinearMap.ext
    refine congrFun (test_dense.equalizer (realOp A s a).continuous R.continuous ?_)
    funext g
    apply test_eq test_dense
    intro f
    simp only [Function.comp_apply]
    rw [wigner_test_disk w hs ha hk]
    exact (kernel_form hr (f.val.comp coordinates) (g.val.comp coordinates)).symm
  rw [he]
  exact hR u

#print axioms pairing_of_uncut

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
