import WFB2EnlargedDisc
import WFB2LocalShot

/-! Lemma 5.5. Compact-uniform finite-time shooting continuity over the
C⁴ closure. This does not assume continuous dependence on the metric.
Derivatives with respect to initial velocity are treated separately. -/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.P1S5Prior Helmholtz.Convexity
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1600000
variable {S : Set Medium}

theorem phase_bound {c M : ℝ} {n : Medium} {x v : Plane} {z : ℝ → PhaseState}
    (hc : 0 < c) (hl : ∀ y, c ≤ n.n y) (hd : Differentiable ℝ n.n)
    (hz : solution n x v z) (hx : ‖x‖ ≤ M) (hv : unitEnergy n (x,v) ≤ M)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    z t ∈ closedBall 0 (M + Real.sqrt (M / c)) := by
  have hb (s : ℝ) : ‖(z s).2‖ ≤ Real.sqrt (M / c) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hc,mul_comm]
    exact ((mul_le_mul_of_nonneg_right (hl _) (sq_nonneg _)).trans_eq
      (metric_speed hd hz s)).trans hv
  have h₁ : ‖(z t).1 - x‖ ≤ Real.sqrt (M / c) := by
    have hm := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f:=fun s => (z s).1) (fun s _ => (components hz s).1.differentiableAt)
      (C:=Real.sqrt (M / c)) (fun s _ => by rw [(components hz s).1.deriv]; exact hb s)
      (mem_univ 0) (mem_univ t)
    rw [hz.1,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] at hm
    exact hm.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) ht.2)
  rw [mem_closedBall_zero_iff,Prod.norm_def]
  refine max_le ?_ ((hb t).trans (le_add_of_nonneg_left ((norm_nonneg _).trans hx)))
  linarith [norm_sub_norm_le (z t).1 x]

theorem exponential_continuous (hs : SimpleFamily S) (hne : S.Nonempty)
    (Z : OrbitFamily (Param S)) (hf : ∀ a x v, solution (media hs a) x v (Z a x v)) :
    Continuous (fun p : Endpoints (Param S) × Plane => exponential Z p.1.1 p.1.2.1 p.2) := by
  obtain ⟨c,hc,_,hmin⟩ := uniform_positive hs hne
  let G := fun p : Endpoints (Param S) × Plane => Z p.1.1 p.1.2.1 p.2
  let E := fun p : Endpoints (Param S) × Plane =>
    unitEnergy (media hs p.1.1) (p.1.2.1,p.2)
  have he : Continuous E := (energy_joint hs).comp
    (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk continuous_snd))
  apply continuous_iff_seqContinuous.mpr
  intro X q ht
  let M := max ‖q.1.2.1‖ (E q) + 1
  let R := M + Real.sqrt (M / c)
  have hx : ‖q.1.2.1‖ < M := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ one_pos)
  have hv : E q < M := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ one_pos)
  have hb (p : Endpoints (Param S) × Plane) (h₁ : ‖p.1.2.1‖ ≤ M) (h₂ : E p ≤ M) :
      ∀ t ∈ Icc (0:ℝ) 1, G p t ∈ closedBall 0 R :=
    phase_bound hc (hmin p.1.1) ((media_spec hs p.1.1).2.2.1.differentiable (by norm_num))
      (hf _ _ _) h₁ h₂
  have hb' : ∀ᶠ i in atTop, ∀ t ∈ Icc (0:ℝ) 1, G (X i) t ∈ closedBall 0 R := by
    filter_upwards [ht.fst_nhds.snd_nhds.fst_nhds.norm.eventually (gt_mem_nhds hx),
      (he.continuousAt.tendsto.comp ht).eventually (gt_mem_nhds hv)] with i hi hi'
    exact hb (X i) (le_of_lt hi) (le_of_lt hi')
  obtain ⟨K,hK⟩ := (field_c1 (media_spec hs q.1.1).2.1.2.1).contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_closedBall (0:PhaseState) R) (isCompact_closedBall _ _)
  have h₀ : Tendsto (fun i => G (X i) 0) atTop (𝓝 (G q 0)) := by
    simp only [G,fun a x v => (hf a x v).1]
    exact ht.fst_nhds.snd_nhds.fst_nhds.prodMk_nhds ht.snd_nhds
  have hl := fixed_flight (x:=fun i => G (X i)) (y:=G q) zero_le_one
    (field_uniform hs ht.fst_nhds.fst_nhds R) hK (fun i => (hf _ _ _).2)
    (hf _ _ _).2 hb' (hb q hx.le hv.le) h₀
  exact hl.fst_nhds

theorem enlarged_disc_of_velocity_derivative (hs : SimpleFamily S) (hne : S.Nonempty)
    (Z : OrbitFamily (Param S)) (hf : ∀ a x v, solution (media hs a) x v (Z a x v))
    (hd : ∀ a x, Differentiable ℝ (exponential Z a x))
    (hj : Continuous (fun p : Endpoints (Param S) × Plane =>
      fderiv ℝ (exponential Z p.1.1 p.1.2.1) p.2)) :
    ∃ b : ℝ, 1 < b ∧ ∀ a, SimpleDisc (media hs a) b := by
  have hc := exponential_continuous hs hne Z hf
  refine simple_disc_of_local_shots hs hne Z hf hc ?_
  intro q hq v hv
  obtain ⟨w,_,hw,hu⟩ := unit_disk_shot (Z:=Z) (media_spec hs q.1).2.1 (hf q.1) hq.2.1 hq.2.2
  apply local_shot_of_derivative hc hd hj hv
  rw [hu v hv]
  exact hw

#print axioms phase_bound
#print axioms exponential_continuous
#print axioms enlarged_disc_of_velocity_derivative
end Helmholtz.Interfaces.RayForms
end
