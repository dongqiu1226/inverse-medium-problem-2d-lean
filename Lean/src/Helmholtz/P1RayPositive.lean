import Helmholtz.RayCompactness

/-!
Class C. Adapted from pending/RayOrder.lean and pending/RayAutomatic.lean.
Lemma 5.5, lines 1629–1685. The original ray representation quantifies
over all measurable representatives. This permits order comparison
without an extra assumption on the pullback of planar null sets by a
single ray, which would generally be false.
-/
noncomputable section
namespace Helmholtz.Interfaces.P1Positive
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Real

theorem supported_sub {v w : Contrast} (hv : Supported v) (hw : Supported w) :
    Supported (v-w) := by
  filter_upwards [hv,hw,Lp.coeFn_sub v w] with x hx hy hs
  intro ho
  rw [hs,Pi.sub_apply,hx ho,hy ho,sub_zero]

theorem supported_smul {v : Contrast} (hv : Supported v) (c : ℝ) :
    Supported (c • v) := by
  filter_upwards [hv,Lp.coeFn_smul c v] with x hx hs
  intro ho
  simp [hs,hx ho]

theorem ray_sub {S : Set Medium} {n : Medium} (hn : n ∈ S)
    {b : ℝ} {u : Rays} {τ : ExitTimes} {J : Medium → Contrast → InData b}
    (hrep : RayRepresentation S b u τ J)
    {v w : Contrast} (hv : Supported v) (hw : Supported w) :
    J n (v-w) = J n v - J n w := by
  let f := fun y => v y - w y
  have hmv := (Lp.stronglyMeasurable v).measurable
  have hmw := (Lp.stronglyMeasurable w).measurable
  have hm : Measurable f := hmv.sub hmw
  have hr := hrep n hn (v-w) (supported_sub hv hw) f hm (Lp.coeFn_sub v w).symm
  have hr₁ := hrep n hn v hv _ hmv ae_eq_rfl
  have hr₂ := hrep n hn w hw _ hmw ae_eq_rfl
  apply Lp.ext
  filter_upwards [hr,hr₁,hr₂,Lp.coeFn_sub (J n v) (J n w)] with q hx h₁ h₂ he
  rw [hx.2,he,Pi.sub_apply,h₁.2,h₂.2,← integral_sub h₁.1 h₂.1]
  apply integral_congr_ae
  filter_upwards with t
  exact sub_div _ _ _

theorem ray_smul {S : Set Medium} {n : Medium} (hn : n ∈ S)
    {b : ℝ} {u : Rays} {τ : ExitTimes} {J : Medium → Contrast → InData b}
    (hrep : RayRepresentation S b u τ J)
    {v : Contrast} (hv : Supported v) (c : ℝ) :
    J n (c • v) = c • J n v := by
  have hmv := (Lp.stronglyMeasurable v).measurable
  have hr := hrep n hn (c • v) (supported_smul hv c) (fun y => c * v y)
    (measurable_const.mul hmv) (Lp.coeFn_smul c v).symm
  have hr₁ := hrep n hn v hv _ hmv ae_eq_rfl
  apply Lp.ext
  filter_upwards [hr,hr₁,Lp.coeFn_smul c (J n v)] with q hx h₁ he
  rw [hx.2,he,Pi.smul_apply,smul_eq_mul,h₁.2,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  exact mul_div_assoc _ _ _

theorem ray_order {S : Set Medium} {n : Medium} (hn : n ∈ S)
    {b : ℝ} {u : Rays} {τ : ExitTimes} {J : Medium → Contrast → InData b}
    (hrep : RayRepresentation S b u τ J)
    {v w : Contrast} (hv : Supported v) (hw : Supported w)
    (hvw : ∀ᵐ x ∂volume, |v x| ≤ w x) :
    ‖J n v‖ ≤ ‖J n w‖ := by
  let g := fun y => max (w y) |v y|
  have he : g =ᵐ[volume] (w : Plane → ℝ) := by
    filter_upwards [hvw] with y hy
    exact max_eq_left hy
  have hmv := (Lp.stronglyMeasurable v).measurable
  have hg : Measurable g := (Lp.stronglyMeasurable w).measurable.max hmv.abs
  have hr := hrep n hn v hv _ hmv ae_eq_rfl
  have hr' := hrep n hn w hw g hg he
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hr,hr'] with q hx hy
  rw [hx.2,hy.2,Real.norm_eq_abs (∫ t in Icc 0 (τ n q),
    g (u n q t).1 / n.n (u n q t).1)]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hx.1.norm hy.1 ?_).trans (le_abs_self _))
  filter_upwards with t
  let y := (u n q t).1
  change ‖v y / n.n y‖ ≤ g y / n.n y
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (n.pos y)]
  exact div_le_div_of_nonneg_right (le_max_right _ _) (n.pos y).le

theorem envelope (v : ℕ → Contrast) (hv : ∀ k, Supported (v k))
    (hs : Summable (fun k => ‖v k‖^2)) :
    ∃ w : Contrast, Supported w ∧ ∀ k, ∀ᵐ y ∂volume, |v k y| ≤ w y := by
  let f := fun (k : ℕ) (x : Plane) => ENNReal.ofReal ((v k x)^2)
  let Y := fun x : Plane => ∑' k, f k x
  have hf (k : ℕ) : Measurable (f k) :=
    ((Lp.stronglyMeasurable (v k)).measurable.pow_const 2).ennreal_ofReal
  have hm : Measurable Y := Measurable.ennreal_tsum hf
  have hsq (k : ℕ) : (∫⁻ x, f k x) = ENNReal.ofReal (‖v k‖^2) := by
    have he : ‖v k‖^2 = ∫ x, (v k x)^2 := by
      simpa only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs] using
        L2.inner_def (𝕜 := ℝ) (v k) (v k)
    rw [he]
    exact (ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq (Lp.memLp (v k)).aestronglyMeasurable).mp (Lp.memLp (v k)))
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
  have hfin : (∫⁻ x, Y x) ≠ ⊤ := by
    unfold Y
    rw [lintegral_tsum (fun k => (hf k).aemeasurable)]
    simp_rw [hsq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  let g := fun x => Real.sqrt (Y x).toReal
  have hgm : Measurable g := hm.ennreal_toReal.sqrt
  have hmem : MemLp g 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hgm.aestronglyMeasurable).mpr
    refine (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin).congr ?_
    filter_upwards with x
    simp only [Real.norm_eq_abs,sq_abs,g,Real.sq_sqrt ENNReal.toReal_nonneg]
  refine ⟨hmem.toLp g,?_,?_⟩
  · have hall : ∀ᵐ x ∂volume, ∀ k, 1 ≤ ‖x‖ → v k x = 0 :=
      ae_all_iff.mpr hv
    filter_upwards [hall,hmem.coeFn_toLp] with x hx he
    intro ho
    have hz (k : ℕ) : f k x = 0 := by simp [f,hx k ho]
    simp [he,g,Y,hz]
  · intro k
    filter_upwards [ae_lt_top hm hfin,hmem.coeFn_toLp] with x hx he
    have ht : f k x ≤ Y x := ENNReal.le_tsum (f := fun j => f j x) k
    have ht' := ENNReal.toReal_mono hx.ne ht
    unfold f at ht'
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at ht'
    rw [he]
    exact Real.le_sqrt_of_sq_le ((sq_abs _).le.trans ht')

theorem ray_bounded {S : Set Medium} {n : Medium} (hn : n ∈ S)
    {b : ℝ} {u : Rays} {τ : ExitTimes} {J : Medium → Contrast → InData b}
    (hrep : RayRepresentation S b u τ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Contrast, Supported v → ‖J n v‖ ≤ C * ‖v‖ := by
  by_contra h
  push Not at h
  have bad (k : ℕ) : ∃ w : Contrast, Supported w ∧
      ‖w‖ ≤ (1/2:ℝ)^k ∧ (k:ℝ) < ‖J n w‖ := by
    let t := (1/2:ℝ)^k
    have ht : 0 < t := by unfold t; positivity
    obtain ⟨v,hv,hv'⟩ := h (((k:ℝ)+1) / t) (by positivity)
    have hv₀ : 0 < ‖v‖ := by
      by_contra! hv₁
      have hz := norm_eq_zero.mp (le_antisymm hv₁ (norm_nonneg _))
      have h0 := ray_smul hn hrep hv 0
      rw [zero_smul,zero_smul] at h0
      simp [hz,h0] at hv'
    let c := t / ‖v‖
    have hc : 0 < c := div_pos ht hv₀
    refine ⟨c • v,supported_smul hv c,?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
      exact (div_mul_cancel₀ t hv₀.ne').le
    · rw [ray_smul hn hrep hv,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
      refine (show (k:ℝ) < k+1 by linarith).trans_le ?_
      calc
        (k:ℝ)+1 = c * ((((k:ℝ)+1)/t) * ‖v‖) := by
          unfold c
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hv'.le hc.le
  choose v hv hvnorm hvbad using bad
  have hs : Summable (fun k => ‖v k‖^2) := by
    have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ (1/2:ℝ)^2)
      (by norm_num)
    refine hg.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    intro k
    rw [← pow_mul,mul_comm 2 k,pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hvnorm k) 2
  obtain ⟨w,hw,hvw⟩ := envelope v hv hs
  obtain ⟨k,hk⟩ := exists_nat_gt ‖J n w‖
  exact hk.not_ge ((hvbad k).le.trans (ray_order hn hrep (hv k) hw (hvw k)))

theorem ray_continuous {S : Set Medium} {n : Medium} (hn : n ∈ S)
    {b : ℝ} {u : Rays} {τ : ExitTimes} {J : Medium → Contrast → InData b}
    (hrep : RayRepresentation S b u τ J) :
    ContinuousOn (J n) {v | Supported v} := by
  obtain ⟨C,hc,hb⟩ := ray_bounded hn hrep
  apply LipschitzOnWith.continuousOn (K := ⟨C,hc.le⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv w hw
  rw [dist_eq_norm,dist_eq_norm,← ray_sub hn hrep hv hw]
  exact hb _ (supported_sub hv hw)

#print axioms envelope
#print axioms ray_bounded
#print axioms ray_continuous
#print axioms supported_sub
#print axioms supported_smul
#print axioms ray_sub
#print axioms ray_smul
#print axioms ray_order
end Helmholtz.Interfaces.P1Positive
end


