import RayRecovery

/-!
Lemma 5.5, lines 1629–1685. The original ray representation quantifies
over all measurable representatives. This permits order comparison
without an extra assumption on the pullback of planar null sets by a
single ray, which would generally be false.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Real

theorem supported_sub {v w : Contrast} (hv : Supported v) (hw : Supported w) :
    Supported (v-w) := by
  filter_upwards [hv,hw,Lp.coeFn_sub v w] with x hx hy hs
  intro ho
  change (v-w : Contrast) x = 0
  rw [hs,Pi.sub_apply,hx ho,hy ho,sub_self]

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

#print axioms supported_sub
#print axioms supported_smul
#print axioms ray_sub
#print axioms ray_smul
#print axioms ray_order
end Helmholtz.Interfaces.RayForms
end
