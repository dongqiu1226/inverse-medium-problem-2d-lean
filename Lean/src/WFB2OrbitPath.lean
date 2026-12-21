import WFB2FlowJoint
import WFB2ExteriorExtension
import WFB2Primitive

/-! Continuous dependence of the full optical path in sup norm.
This proof uses the original C⁴ compactification via uniform
field convergence and the fixed unit-time energy bound. -/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.P1S5Prior Helmholtz.Convexity
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff unitInterval NNReal
set_option maxHeartbeats 1600000
variable {S : Set Medium}

def canonicalOrbit (hs : SimpleFamily S) : OrbitFamily (Param S) :=
  fun a x v => Classical.choose (global_optical_solution (media_spec hs a).2.1 x v)

theorem canonical_solution (hs : SimpleFamily S) (a : Param S) (x v : Plane) :
    solution (media hs a) x v (canonicalOrbit hs a x v) :=
  Classical.choose_spec (global_optical_solution (media_spec hs a).2.1 x v)

def phasePath (hs : SimpleFamily S) (a : Param S) (p : PhaseState) : C(I,PhaseState) where
  toFun t := canonicalOrbit hs a p.1 p.2 (t:ℝ)
  continuous_toFun :=
    (continuous_iff_continuousAt.mpr (fun t =>
      ((canonical_solution hs a p.1 p.2).2 t).continuousAt)).comp continuous_subtype_val

theorem uniform_path_stability {F : ℕ → PhaseState → PhaseState} {G : PhaseState → PhaseState}
    {x : ℕ → ℝ → PhaseState} {y : ℝ → PhaseState}
    {K : ℝ≥0} {A : Set PhaseState}
    (hf : TendstoUniformlyOn F G atTop A) (hg : LipschitzOnWith K G A)
    (hx : ∀ i t, HasDerivAt (x i) (F i (x i t)) t)
    (hy : ∀ t, HasDerivAt y (G (y t)) t)
    (hA : ∀ᶠ i in atTop, ∀ t ∈ Icc (0:ℝ) 1, x i t ∈ A)
    (hB : ∀ t ∈ Icc (0:ℝ) 1, y t ∈ A)
    (h₀ : Tendsto (fun i => x i 0) atTop (𝓝 (y 0))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t : I, dist (x i t) (y t) ≤ ε := by
  intro ε hε
  obtain ⟨δ,hδ,hε'⟩ := gronwall_small K 1 hε
  filter_upwards [hA,Metric.tendsto_nhds.mp h₀ δ hδ,
    Metric.tendstoUniformlyOn_iff.mp hf δ hδ] with i hi hinit hcl
  intro t
  have hx' : Continuous (x i) := continuous_iff_continuousAt.mpr fun t => (hx i t).continuousAt
  have hy' : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  have h := dist_le_of_approx_trajectories_ODE_of_mem (s:=fun _ => A)
    (v:=fun _ => G) (f':=fun t => F i (x i t)) (g':=fun t => G (y t))
    (a:=0) (b:=1) (εf:=δ) (εg:=0) (fun _ _ => hg)
    hx'.continuousOn (fun s _ => (hx i s).hasDerivWithinAt)
    (fun s hs => by rw [dist_comm]; exact (hcl _ (hi s (Ico_subset_Icc_self hs))).le)
    (fun s hs => hi s (Ico_subset_Icc_self hs))
    hy'.continuousOn (fun s _ => (hy s).hasDerivWithinAt) (fun _ _ => le_of_eq (dist_self _))
    (fun s hs => hB s (Ico_subset_Icc_self hs)) hinit.le t t.property
  rw [add_zero,sub_zero] at h
  exact h.trans ((gronwallBound_mono hδ.le hδ.le K.coe_nonneg t.property.2).trans hε'.le)

theorem phase_path_continuous (hs : SimpleFamily S) (hne : S.Nonempty) :
    Continuous (Function.uncurry (phasePath hs)) := by
  obtain ⟨c,hc,_,hmin⟩ := uniform_positive hs hne
  let G := fun p : Param S × PhaseState => canonicalOrbit hs p.1 p.2.1 p.2.2
  let E := fun p : Param S × PhaseState => unitEnergy (media hs p.1) p.2
  have he : Continuous E := energy_joint hs
  apply continuous_iff_seqContinuous.mpr
  intro X q ht
  let M := max ‖q.2.1‖ (E q) + 1
  let R := M + Real.sqrt (M / c)
  have hx : ‖q.2.1‖ < M := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ one_pos)
  have hv : E q < M := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ one_pos)
  have hb (p : Param S × PhaseState) (h₁ : ‖p.2.1‖ ≤ M) (h₂ : E p ≤ M) :
      ∀ t ∈ Icc (0:ℝ) 1, G p t ∈ closedBall 0 R :=
    phase_bound hc (hmin p.1) ((media_spec hs p.1).2.2.1.differentiable (by norm_num))
      (canonical_solution hs p.1 p.2.1 p.2.2) h₁ h₂
  have hb' : ∀ᶠ i in atTop, ∀ t ∈ Icc (0:ℝ) 1, G (X i) t ∈ closedBall 0 R := by
    filter_upwards [ht.snd_nhds.fst_nhds.norm.eventually (gt_mem_nhds hx),
      (he.continuousAt.tendsto.comp ht).eventually (gt_mem_nhds hv)] with i hi hi'
    exact hb (X i) (le_of_lt hi) (le_of_lt hi')
  obtain ⟨K,hK⟩ := (field_c1 (media_spec hs q.1).2.1.2.1).contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_closedBall (0:PhaseState) R) (isCompact_closedBall _ _)
  have h₀ : Tendsto (fun i => G (X i) 0) atTop (𝓝 (G q 0)) := by
    simp only [G,fun a x v => (canonical_solution hs a x v).1]
    exact ht.snd_nhds
  have hl := uniform_path_stability (x:=fun i => G (X i)) (y:=G q)
    (field_uniform hs ht.fst_nhds R) hK
    (fun i => (canonical_solution hs (X i).1 (X i).2.1 (X i).2.2).2)
    (canonical_solution hs q.1 q.2.1 q.2.2).2 hb' (hb q hx.le hv.le) h₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hl (ε/2) (half_pos hε)] with i hi
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  exact (ContinuousMap.dist_le (half_pos hε).le).mpr hi

#print axioms canonical_solution
#print axioms uniform_path_stability
#print axioms phase_path_continuous
end Helmholtz.Interfaces.RayForms
end
