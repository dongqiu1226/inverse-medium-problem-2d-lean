import WindowPacket

/-!
Section 4.3. A uniform finite-interval tail bound after averaging
over the spectral parameter. All constants are independent of the
terminal time S, ε and the spectral representation.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone

open Set MeasureTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {E : Ω → ℝ} {σ h ε Λ : ℝ} {U : ℝ → Op} {Q : Op}
variable {f : Signal} {a b T S : ℝ}

theorem weighted_interchange
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    (hf : InBand Φ E Λ f) (g : Signal)
    (hσ : |σ| = 1) (hh : 0 < h) (he : 0 ≤ ε)
    (hab : a ≤ b) (ht : 0 ≤ T) (hs : T ≤ S)
    {w : ℝ → ℂ} (hw : Continuous w) :
    IntegrableOn (fun k => w k * inner ℂ g (timePiece U σ h k ε T S f)) (Ioc a b) ∧
    IntegrableOn (averagedDrive U σ h ε a b w f g) (Ioc T S) ∧
    (∫ k in Ioc a b, w k * inner ℂ g (timePiece U σ h k ε T S f)) =
      ∫ t in Ioc T S, averagedDrive U σ h ε a b w f g t := by
  let ν := volume.restrict (Ioc a b)
  let η := volume.restrict (Ioc T S)
  let F := fun k t => w k * inner ℂ g (drive U σ h k ε f t)
  have hut : Continuous (fun t => U t f) := continuous_iff_continuousAt.mpr
    fun t => (band_evolves ev clip hΛ hf t).2.2.continuousAt
  have hc : Continuous (Function.uncurry F) := by
    have hu' : Continuous (fun p : ℝ × ℝ => U p.2 f) := hut.comp continuous_snd
    unfold F Function.uncurry drive wave damp pole
    fun_prop
  have hwi : Integrable w ν := (hw.intervalIntegrable a b).1
  let D := ‖g‖*(h⁻¹*‖f‖)
  have hfi : Integrable (Function.uncurry F) (ν.prod η) := by
    refine (integrable_prod_iff' hc.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · refine Filter.Eventually.of_forall fun t => ?_
      have hct : Continuous (fun k => F k t) := hc.comp (continuous_id.prodMk continuous_const)
      exact (hct.intervalIntegrable a b).1
    · have hi : Integrable (fun _ => (∫ k, ‖w k‖*D ∂ν)) η := integrable_const _
      refine hi.mono_nonneg
        (hc.stronglyMeasurable.norm.integral_prod_left' (μ := ν)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hmem
      have hct : Continuous (fun k => F k t) := hc.comp (continuous_id.prodMk continuous_const)
      have hit : Integrable (fun k => F k t) ν := (hct.intervalIntegrable a b).1
      refine integral_mono hit.norm (hwi.norm.mul_const D) ?_
      intro k
      have htn := ht.trans hmem.1.le
      have hb : ‖damp σ h k ε t‖ ≤ 1 := by
        rw [damp_norm hσ,Real.exp_le_one_iff]
        exact neg_nonpos.mpr (div_nonneg (mul_nonneg he htn) hh.le)
      change ‖w k * inner ℂ g (drive U σ h k ε f t)‖ ≤ _
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
      unfold D
      rw [drive,wave,norm_smul,norm_smul,rate_norm hσ hh,damp_norm hσ,evolution_norm ev]
      rw [damp_norm hσ] at hb
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hb)
          (by positivity)) (norm_nonneg _)
  have hpiece : (fun k => w k * inner ℂ g (timePiece U σ h k ε T S f)) =
      (fun k => ∫ t, F k t ∂η) := by
    funext k
    have hi : Integrable (drive U σ h k ε f) η :=
      ((drive_continuous ev clip hΛ hf k ε).intervalIntegrable T S).1
    rw [timePiece,intervalIntegral.integral_of_le hs]
    have hm := (((innerSL ℂ g).restrictScalars ℝ).integral_comp_comm hi).symm
    change inner ℂ g (∫ t, drive U σ h k ε f t ∂η) =
      ∫ t, inner ℂ g (drive U σ h k ε f t) ∂η at hm
    rw [hm,← integral_const_mul]
  rw [hpiece]
  exact ⟨hfi.integral_prod_left,hfi.integral_prod_right,integral_integral_swap hfi⟩


theorem inverse_square_integral (ht : 0 < T) (hs : T ≤ S) :
    IntegrableOn (fun t : ℝ => 1/t^2) (Ioc T S) ∧
      (∫ t in Ioc T S, 1/t^2) ≤ 1/T := by
  have hc : ContinuousOn (fun t : ℝ => 1/t^2) (Icc T S) := by
    refine continuousOn_const.div (continuous_id.pow 2).continuousOn ?_
    exact fun t ht' => pow_ne_zero 2 (ht.trans_le ht'.1).ne'
  have hi : IntervalIntegrable (fun t : ℝ => 1/t^2) volume T S := hc.intervalIntegrable_of_Icc hs
  have hd (t : ℝ) (hu : t ∈ uIcc T S) :
      HasDerivAt (fun t : ℝ => -(t⁻¹)) (1/t^2) t := by
    rw [uIcc_of_le hs] at hu
    simpa [neg_div] using! ((hasDerivAt_id' t).inv (ht.trans_le hu.1).ne').neg
  refine ⟨hi.1,?_⟩
  rw [← intervalIntegral.integral_of_le hs,intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
    one_div]
  have hS := inv_nonneg.mpr (ht.le.trans hs)
  linarith

theorem packet_tail
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    (hf : InBand Φ E Λ f) (g : Signal)
    (hσ : |σ| = 1) (hh : 0 < h) (he : 0 ≤ ε)
    (hab : a ≤ b) (ht : 0 < T) (hs : T ≤ S)
    (w : ℕ → ℝ → ℂ) (hc : ∀ j, Continuous (w j))
    (hd : ∀ j x, x ∈ Icc a b → HasDerivAt (w j) (w (j+1) x) x)
    (edge : ∀ j, w j a = 0 ∧ w j b = 0) (n : ℕ) :
    ‖∫ k in Ioc a b, w 0 k * inner ℂ g (timePiece U σ h k ε T S f)‖ ≤
      ((∫ k in Ioc a b, ‖w (n+2) k‖)*h^(n+1)/T^(n+1))*‖f‖*‖g‖ := by
  obtain ⟨_,hi,heq⟩ := weighted_interchange ev clip hΛ hf g hσ hh he hab ht.le hs (hc 0)
  let K := (∫ k in Ioc a b, ‖w (n+2) k‖)*h^(n+1)/T^n*‖f‖*‖g‖
  have hnn : 0 ≤ ∫ k in Ioc a b, ‖w (n+2) k‖ := integral_nonneg fun _ => norm_nonneg _
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨hint,hbd⟩ := inverse_square_integral ht hs
  rw [heq]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hi.norm (hint.const_mul K) ?_).trans ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hmem
    exact averaged_bound ev hσ hh he hab ht hmem.1.le w hc hd edge f g n
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hbd hK).trans_eq ?_
    unfold K
    rw [pow_succ T n]
    field_simp [ht.ne'] <;> ring

#print axioms weighted_interchange
#print axioms inverse_square_integral
#print axioms packet_tail

end Helmholtz.Nontrapping.WindowCommutators.Stone
end
