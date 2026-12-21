import NextA1FlatJets

/-! Point evaluation for a compactly localized weak second jet.
The exact two-dimensional Bessel row norm gives h⁻¹. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc.Flat
open Set Filter MeasureTheory FourierTransform
open scoped Real ContDiff Topology
open Helmholtz.Direct.Comparison
open Helmholtz.P1S4Resolvent (energy symbol weight area weight_mem norm_weight)

variable {r h : ℝ} {v w F D E G J : Signal}

def graph (F G J : Signal) (h : ℝ) := F - ((h:ℂ)^2) • (G+J)

theorem graph_fourier (hx : Component F v D G 0 r) (hy : Component F w E J 1 r)
    (h : ℝ) :
    ∀ᵐ ξ : Plane, (𝓕 F : Signal) ξ =
      Helmholtz.P1S4Resolvent.weight 1 h ξ * (𝓕 (graph F G J h) : Signal) ξ := by
  unfold graph
  have hlin : (𝓕 (F - ((h:ℂ)^2) • (G+J)) : Signal) =
      𝓕 F - ((h:ℂ)^2) • (𝓕 G + 𝓕 J : Signal) := by
    let A := Lp.fourierTransformₗᵢ Plane ℂ
    change A (F - ((h:ℂ)^2) • (G+J)) = A F - ((h:ℂ)^2) • (A G + A J)
    rw [map_sub,map_smul,map_add]
  rw [hlin]
  filter_upwards [hx.second,hy.second,Lp.coeFn_add (𝓕 G) (𝓕 J),
    Lp.coeFn_smul ((h:ℂ)^2) (𝓕 G + 𝓕 J : Signal),
    Lp.coeFn_sub (𝓕 F) (((h:ℂ)^2) • (𝓕 G + 𝓕 J : Signal))] with ξ hu hv ha hb hc
  rw [hc,Pi.sub_apply,hb,Pi.smul_apply,smul_eq_mul,ha,Pi.add_apply,hu,hv,← add_mul]
  have hs : phase 0 ξ ^ 2 + phase 1 ξ ^ 2 = -(((2*π)^2*‖ξ‖^2:ℝ):ℂ) := by
    unfold phase
    rw [planeExponent_sq,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow]
  have hn : ((1+energy h ξ:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by unfold energy; positivity)
  rw [hs,Helmholtz.P1S4Resolvent.weight,Helmholtz.P1S4Resolvent.symbol,Complex.ofReal_inv]
  apply (mul_left_cancel₀ hn)
  rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  unfold energy
  push_cast
  ring

theorem l1_bound {A B : Signal} (hh : 0 < h)
    (he : ∀ᵐ ξ : Plane, A ξ = Helmholtz.P1S4Resolvent.weight 1 h ξ * B ξ) :
    Integrable (⇑A) ∧ (∫ ξ, ‖A ξ‖) ≤ Helmholtz.P1S4Resolvent.area 1 / h * ‖B‖ := by
  let W : Signal := (weight_mem zero_lt_one hh).toLp _
  have hw : (⇑W) =ᵐ[volume] Helmholtz.P1S4Resolvent.weight 1 h := (weight_mem zero_lt_one hh).coeFn_toLp
  have ht : (fun x => ‖A x‖) =ᵐ[volume] (fun x => ‖W x‖*‖B x‖) := by
    filter_upwards [he,hw] with ξ hx hy
    rw [hx,hy,norm_mul]
  obtain ⟨hi,hb⟩ := plane_product W B
  refine ⟨hi.mono' (Lp.aestronglyMeasurable A) (ht.mono fun _ hx => hx.le),?_⟩
  rw [integral_congr_ae ht,← norm_weight zero_lt_one hh]
  exact hb

theorem point_eval (hx : Component F v D G 0 r) (hy : Component F w E J 1 r)
    (hh : 0 < h) {f : Plane → ℂ} (hc : Continuous f)
    (hf : (⇑F) =ᵐ[volume] f) (x : Plane) :
    h*‖f x‖ ≤ Helmholtz.P1S4Resolvent.area 1 * (‖F‖ + h^2*(‖G‖ + ‖J‖)) := by
  obtain ⟨hi,hb⟩ := l1_bound hh (graph_fourier hx hy h)
  have he := P1Quarter.inverse_rep (𝓕 F) hi
  rw [fourierInv_fourier_eq] at he
  have hcont : Continuous (𝓕⁻ (⇑(𝓕 F : Signal))) :=
    VectorFourier.fourierIntegral_continuous (L := -innerₗ Plane)
      Real.continuous_fourierChar continuous_inner.neg hi
  have hfun := Measure.eq_of_ae_eq (hf.symm.trans he) hc hcont
  have hm : ‖f x‖ ≤ ∫ ξ, ‖(𝓕 F : Signal) ξ‖ := by
    rw [hfun]
    exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have ht : ‖graph F G J h‖ ≤ ‖F‖+h^2*(‖G‖+‖J‖) := by
    unfold graph
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)
  rw [Lp.norm_fourier_eq] at hb
  refine (mul_le_mul_of_nonneg_left (hm.trans hb) hh.le).trans ?_
  rw [← mul_assoc,mul_div_cancel₀ _ hh.ne']
  exact mul_le_mul_of_nonneg_left ht (by unfold Helmholtz.P1S4Resolvent.area; positivity)

end Helmholtz.Nontrapping.ShellGain.Arc.Flat
end
