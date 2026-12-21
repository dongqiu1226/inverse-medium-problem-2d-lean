import WFC1FinishRigid

/-! Rigid transport of local L² tightness. A translation modulates
the sample by a unit complex number. The orthogonal part preserves
both Lebesgue measure and the frequency cutoff. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
variable {U : Set ℂ} {L : ℂ ≃ₗᵢ[ℝ] ℂ} {b z : ℂ} {t : ℕ → ℝ}

theorem moved_sample {u v : Waves area}
    (hv : ∀ᵐ x ∂area, coordinates x ∈ U → v x = extendDisk u (L (coordinates x)+b))
    (φ : C(ℂ,ℝ)) (hs : Function.support φ ⊆ U)
    (hd : Function.support φ ⊆ Metric.closedBall (0:ℂ) 4) (s : ℝ) (ξ : ℂ) :
    ‖sample φ s ξ v‖ = ‖sample (movedTest L b φ) s (L ξ) u‖ := by
  let c := Complex.exp (((inner ℝ b (L ξ) / s : ℝ) : ℂ) * Complex.I)
  have hc : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hp (x : ℂ) :
      planeProbe (movedTest L b φ) s (L ξ) (L x+b) = c • planeProbe φ s ξ x := by
    simp only [planeProbe,movedTest,ContinuousMap.coe_mk,add_sub_cancel_right,L.symm_apply_apply,
      inner_add_left,L.inner_map_map,add_div,Complex.ofReal_add,add_mul,Complex.exp_add,
      smul_eq_mul,c]
    ring
  have he : sample (movedTest L b φ) s (L ξ) u = conj c * sample φ s ξ v := by
    rw [sample_integral,← rigid_integral L b,
      germ_integral (τ:=fun x => L x+b) hv φ hs hd,← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp only; rw [hp,inner_smul_left] <;> rfl
  rw [he,norm_mul,RCLike.norm_conj,hc,one_mul]

theorem moved_outside {u v : Waves area}
    (hv : ∀ᵐ x ∂area, coordinates x ∈ U → v x = extendDisk u (L (coordinates x)+b))
    (φ : C(ℂ,ℝ)) (hs : Function.support φ ⊆ U)
    (hd : Function.support φ ⊆ Metric.closedBall (0:ℂ) 4) (s R : ℝ) :
    outside φ R s v = outside (movedTest L b φ) R s u := by
  let D := (Metric.closedBall (0:ℂ) R)ᶜ
  have hm : MeasurableSet D := Metric.isClosed_closedBall.measurableSet.compl
  have ht := L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
    (D.indicator (power (movedTest L b φ) s u))
  rw [outside,outside,← integral_indicator hm,← integral_indicator hm,← ht]
  apply integral_congr_ae
  filter_upwards with ξ
  have he : L ξ ∈ D ↔ ξ ∈ D := by simp [D,Metric.mem_closedBall]
  by_cases h : ξ ∈ D
  · rw [indicator_of_mem h,indicator_of_mem (he.mpr h),power,power,
      moved_sample hv φ hs hd]
  rw [indicator_of_notMem h,indicator_of_notMem (mt he.mp h)]

theorem tight_pull {u v : ℕ → Waves area} {τ : ℂ → ℂ}
    (h : Isometry τ) (ho : IsOpen U) (hz : z ∈ U) (hd : ‖z‖ < 4)
    (hv : ∀ n, ∀ᵐ x ∂area, coordinates x ∈ U → v n x = extendDisk (u n) (τ (coordinates x)))
    (hu : TightAt t u (τ z)) : TightAt t v z := by
  obtain ⟨L,b,rfl⟩ := rigid_form h
  obtain ⟨r,hr,R,H⟩ := hu
  have hV : U ∩ Metric.ball (0:ℂ) 4 ∈ 𝓝 z :=
    inter_mem (ho.mem_nhds hz) (Metric.isOpen_ball.mem_nhds
      (by simpa [Metric.mem_ball] using hd))
  obtain ⟨s,hs,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  refine ⟨min r s,lt_min hr hs,R,?_⟩
  intro T hT φ hφ _ hs'
  have ht' := ((subset_tsupport φ).trans hs').trans
    ((Metric.closedBall_subset_closedBall (min_le_right _ _)).trans hsub)
  have h₁ : Function.support φ ⊆ U := ht'.trans inter_subset_left
  have h₂ : Function.support φ ⊆ Metric.closedBall (0:ℂ) 4 :=
    ht'.trans (inter_subset_right.trans Metric.ball_subset_closedBall)
  obtain ⟨h₃,h₄,h₅⟩ := moved_test (b:=b) L φ hφ
    (hs'.trans (Metric.closedBall_subset_closedBall (min_le_left _ _)))
  have he (n) := moved_outside (L:=L) (b:=b) (hv n) φ h₁ h₂ (t n) T
  simp_rw [he]
  exact H T hT _ h₃ h₄ h₅

#print axioms tight_pull
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
