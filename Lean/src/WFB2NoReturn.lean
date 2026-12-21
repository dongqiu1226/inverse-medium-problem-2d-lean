import P1S5UniformFlight

/-! Lemma 5.5. A geodesic chord with endpoints in the enlarged
closed disk stays inside it. At an exterior maximum, compare the
actual orbit with the tangent Euclidean line by ODE uniqueness. -/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Convexity
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1200000
variable {n : Medium} {x v : Plane} {z : ℝ → PhaseState} {b : ℝ}

theorem phase_uniqueness (hn : ContDiff ℝ 2 n.n) {f g : ℝ → PhaseState}
    (hf : ∀ t, HasDerivAt f (geodesicField n (f t)) t)
    (hg : ∀ t, HasDerivAt g (geodesicField n (g t)) t)
    {u : ℝ} (he : f u = g u) : f = g := by
  funext t
  let a := min t u - 1
  let d := max t u + 1
  have hu : u ∈ Ioo a d := ⟨(sub_lt_self _ one_pos).trans_le (min_le_right _ _),
    (le_max_right _ _).trans_lt (lt_add_of_pos_right _ one_pos)⟩
  have ht : t ∈ Icc a d := ⟨(sub_le_self _ zero_le_one).trans (min_le_left _ _),
    (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)⟩
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hd : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=a) (b:=d)).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨N,hN⟩ := (isCompact_Icc (a:=a) (b:=d)).exists_bound_of_continuousOn hd.continuousOn
  obtain ⟨K,hK⟩ := (field_c1 hn).contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0:PhaseState) (max M N)) (isCompact_closedBall _ _)
  exact ODE_solution_unique_of_mem_Icc (v:=fun _ => geodesicField n)
    (s:=fun _ => closedBall (0:PhaseState) (max M N)) (fun _ _ => hK) hu
    hc.continuousOn (fun r _ => hf r)
    (fun r hr => mem_closedBall_zero_iff.mpr
      ((hM r (Ioo_subset_Icc_self hr)).trans (le_max_left _ _)))
    hd.continuousOn (fun r _ => hg r)
    (fun r hr => mem_closedBall_zero_iff.mpr
      ((hN r (Ioo_subset_Icc_self hr)).trans (le_max_right _ _))) he ht

theorem exterior_acceleration (n : Medium) (hx : 1 < ‖x‖) (v : Plane) :
    accelerationTerm n x v = 0 := by
  have he : n.n =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact n.exterior y (le_of_lt hy)
  have h₀ : fderiv ℝ n.n x = 0 := by rw [he.fderiv_eq]; simp
  simp [accelerationTerm,gradient,h₀]

theorem tangent_free_line (n : Medium) (hx : 1 < ‖x‖) (hv : inner ℝ x v = 0) (u : ℝ) :
    ∃ f : ℝ → PhaseState, f u = (x,v) ∧
      (∀ t, HasDerivAt f (geodesicField n (f t)) t) ∧ ∀ t, ‖x‖ ≤ ‖(f t).1‖ := by
  let f := fun t : ℝ => (x + (t-u) • v,v)
  have hr (t : ℝ) : ‖x‖ ≤ ‖(f t).1‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    change _ ≤ ‖x + (t-u) • v‖ ^ 2
    rw [norm_add_sq_real,real_inner_smul_right,hv]
    nlinarith only [sq_nonneg ‖(t-u) • v‖]
  refine ⟨f,by simp [f],?_,hr⟩
  intro t
  rw [geodesicField,exterior_acceleration n (hx.trans_le (hr t)),neg_zero]
  simpa only [f,one_smul] using
    ((((hasDerivAt_id' t).sub_const u).smul_const v).const_add x).prodMk (hasDerivAt_const t v)

theorem geodesic_chord_inside (hn : ContDiff ℝ 2 n.n) (hb : 1 ≤ b)
    (hz : solution n x v z) (hx : ‖x‖ ≤ b) (hy : ‖(z 1).1‖ ≤ b) :
    ∀ t ∈ Icc (0:ℝ) 1, ‖(z t).1‖ ≤ b := by
  intro t ht
  have hc : Continuous (fun s => ‖(z s).1‖) :=
    (continuous_iff_continuousAt.mpr (fun s => (components hz s).1.continuousAt)).norm
  obtain ⟨u,hu,hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (show (Icc (0:ℝ) 1).Nonempty from ⟨t,ht⟩) hc.continuousOn
  by_contra! h
  have he : b < ‖(z u).1‖ := h.trans_le (hmax ht)
  have hu₀ : 0 < u := hu.1.lt_of_ne (by
    intro heq
    rw [← heq,hz.1] at he
    exact he.not_ge hx)
  have hu₁ : u < 1 := hu.2.lt_of_ne (by
    intro heq
    rw [heq] at he
    exact he.not_ge hy)
  have hm : IsLocalMax (fun s => inner ℝ (z u).1 (z s).1) u := by
    filter_upwards [hmax.isLocalMax (Icc_mem_nhds hu₀ hu₁)] with s hs
    change inner ℝ (z u).1 (z s).1 ≤ inner ℝ (z u).1 (z u).1
    rw [real_inner_self_eq_norm_sq,sq]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
  have hd : HasDerivAt (fun s => inner ℝ (z u).1 (z s).1)
      (inner ℝ (z u).1 (z u).2) u :=
    (innerSL ℝ (z u).1).hasFDerivAt.comp_hasDerivAt u (components hz u).1
  obtain ⟨f,hf,hf',hr⟩ := tangent_free_line n (hb.trans_lt he) (hm.hasDerivAt_eq_zero hd) u
  have heq : f = z := phase_uniqueness hn hf' hz.2 hf
  have hh := hr 0
  rw [heq,hz.1] at hh
  exact he.not_ge (hh.trans hx)

#print axioms phase_uniqueness
#print axioms exterior_acceleration
#print axioms tangent_free_line
#print axioms geodesic_chord_inside
end Helmholtz.Interfaces.RayForms
end
