import Helmholtz.Interfaces

/-!
Class C. Lemma 5.5, source/main.tex 1629–1642.
Start a unit optical ray with the prescribed incoming momentum.
The strictly inward initial derivative and pointwise escape give
the first positive boundary hit, including strict interiority.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Convexity MeasureTheory Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 1450000

variable {b a T : ℝ} {n : Medium} {q : ℝ × ℝ}

theorem initial_descent {f : ℝ → ℝ} (hd : HasDerivAt f a 0) (ha : a < 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioo 0 r, f t < f 0 := by
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), slope f 0 t < 0 :=
    (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).eventually (gt_mem_nhds ha)
  obtain ⟨r,hr,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine ⟨r,hr,?_⟩
  intro t ht
  have h₁ : slope f 0 t < 0 := hs ht
  rw [slope_def_field,sub_zero,div_lt_iff₀ ht.1,zero_mul,sub_neg] at h₁
  exact h₁

theorem first_return {f : ℝ → ℝ} (hc : Continuous f) (hd : HasDerivAt f a 0)
    (ha : a < 0) (ht : 0 < T) (he : f 0 < f T) :
    ∃ s : ℝ, 0 < s ∧ f s = f 0 ∧ ∀ t ∈ Ioo 0 s, f t < f 0 := by
  obtain ⟨r,hr,hh⟩ := initial_descent hd ha
  let d := min (r/2) T
  have h₀ : 0 < d := by unfold d; positivity
  have hd' : d < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hv := hh d ⟨h₀,hd'⟩
  have hx := intermediate_value_Icc (min_le_right (r/2) T) hc.continuousOn ⟨hv.le,he.le⟩
  let K := Icc d T ∩ f ⁻¹' {f 0}
  have hk : IsCompact K := isCompact_Icc.inter_right ((isClosed_singleton).preimage hc)
  obtain ⟨s,hs,hmin⟩ := hk.exists_isMinOn (by
    obtain ⟨s,hs,h⟩ := hx
    exact ⟨s,hs,h⟩) continuous_id.continuousOn
  refine ⟨s,h₀.trans_le hs.1.1,hs.2,?_⟩
  intro t ht'
  by_cases htd : t < d
  · exact hh t ⟨ht'.1,htd.trans hd'⟩
  by_contra! h
  obtain ⟨v,hv',he'⟩ := intermediate_value_Icc (le_of_not_gt htd) hc.continuousOn
    (show f 0 ∈ Icc (f d) (f t) from ⟨hv.le,h⟩)
  exact ht'.2.not_ge ((hmin (show v ∈ K from
    ⟨⟨hv'.1,hv'.2.trans (ht'.2.le.trans hs.1.2)⟩,he'⟩)).trans hv'.2)

theorem radial_unit (θ : ℝ) : ‖radial θ‖ = 1 := by
  have h : ‖radial θ‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,radial,inner_add_left]
    simp only [inner_add_right,
      PiLp.inner_apply,Fin.sum_univ_two]
    norm_num [PiLp.single_apply]
  nlinarith [norm_nonneg (radial θ)]

theorem radial_orthogonal (θ : ℝ) :
    inner ℝ (radial θ) (radial (θ+Real.pi/2)) = 0 := by
  unfold radial
  rw [inner_add_left]
  simp only [inner_add_right,
    PiLp.inner_apply,Fin.sum_univ_two,
    Real.sin_add_pi_div_two,Real.cos_add_pi_div_two]
  norm_num [PiLp.single_apply]
  ring

theorem entry_laws (hb : 1 < b) (hq : q ∈ incomingWindow b) :
    ‖b • radial (q.1/b)‖ = b ∧ ‖entryVelocity b q‖^2 = 1 ∧
      inner ℝ (b • radial (q.1/b)) (entryVelocity b q) < 0 := by
  have h₀ : 0 < b := by linarith
  have h₁ : 0 < 1-q.2^2 := by nlinarith [hq.2.1,hq.2.2]
  refine ⟨by rw [norm_smul,Real.norm_eq_abs,abs_of_pos h₀,radial_unit,mul_one],?_,?_⟩
  · rw [entryVelocity,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm,radial_orthogonal,norm_smul,norm_smul,radial_unit,radial_unit,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs,Real.sq_sqrt h₁.le]
    ring
  rw [entryVelocity,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    radial_orthogonal,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,radial_unit]
  simp only [one_pow,mul_one,mul_zero,zero_sub,neg_lt_zero]
  positivity

theorem one_ray (hb : 1 < b) (hn : SimpleDisc n b) (hq : q ∈ incomingWindow b) :
    ∃ (x : ℝ → Pair) (s : ℝ),
      solution n (b • radial (q.1/b)) (entryVelocity b q) x ∧
      0 < s ∧ ‖(x s).1‖ = b ∧ (∀ t ∈ Ioo 0 s, ‖(x t).1‖ < b) ∧
      ∀ t ∈ Icc 0 s, n.n (x t).1 * ‖(x t).2‖^2 = 1 := by
  obtain ⟨hp,hv,hi⟩ := entry_laws hb hq
  let v := entryVelocity b q
  obtain ⟨flow,_,hflow,hreach,_⟩ := hn.2.2 _ (mem_closedBall_zero_iff.mpr hp.le)
  have hne : v ≠ 0 := by intro h; change ‖v‖^2 = 1 at hv; simp [h] at hv
  obtain ⟨T,hT,he⟩ := hreach v hne
  let x := flow v
  have hx : solution n (b • radial (q.1/b)) v x := (hflow v).1
  let f := fun t => ‖(x t).1‖^2
  have hc : Continuous f := continuous_iff_continuousAt.mpr
    fun t => (components hx t).1.norm_sq.continuousAt
  have hf : f 0 = b^2 := by simp only [f,hx.1,hp]
  have hd : HasDerivAt f (2 * inner ℝ (x 0).1 (x 0).2) 0 := (components hx 0).1.norm_sq
  have hneg : 2 * inner ℝ (x 0).1 (x 0).2 < 0 := by
    rw [hx.1]
    exact mul_neg_of_pos_of_neg (by norm_num) hi
  have h0 : 0 < b := by linarith
  have hlast : f 0 < f T := by
    rw [hf]
    change b^2 < ‖(flow v T).1‖^2
    nlinarith
  obtain ⟨s,hs,hs',hr⟩ := first_return hc hd hneg hT hlast
  refine ⟨x,s,hx,hs,?_,?_,?_⟩
  · exact (sq_eq_sq₀ (norm_nonneg _) h0.le).mp (hs'.trans hf)
  · intro t ht
    have h : ‖(x t).1‖^2 < b^2 := (hr _ ht).trans_eq hf
    nlinarith
  intro t _
  rw [metric_speed (hn.2.1.differentiable (by norm_num)) hx t,
    n.exterior _ (by rw [hp];exact hb.le),one_mul]
  exact hv

#print axioms initial_descent
#print axioms first_return
#print axioms radial_unit
#print axioms radial_orthogonal
#print axioms entry_laws
#print axioms one_ray
end Helmholtz.Interfaces.RayForms
end
