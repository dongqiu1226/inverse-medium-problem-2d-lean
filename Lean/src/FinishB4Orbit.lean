import FinishB4Field

/-! Global geodesics for all coefficients in the C² space. Use the
frozen-energy construction of §2 and the metric Legendre map. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Smoothing.Disk
open Helmholtz.Data Helmholtz.Interfaces.RayForms Helmholtz.Convexity
open Helmholtz.Concentration.Shortening.Rounding.Coarse
set_option synthInstance.maxHeartbeats 120000
open Set Filter Metric
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 2400

theorem point_bounds (n : Medium) :
    ∃ a b : ℝ, 0 < a ∧ (∀ y, a ≤ n.n y) ∧ ∀ y, n.n y ≤ b := by
  have hn : (closedBall (0:Plane) 1).Nonempty := ⟨0,mem_closedBall_self zero_le_one⟩
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall _ _).exists_isMinOn hn n.cont.continuousOn
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall _ _).exists_isMaxOn hn n.cont.continuousOn
  refine ⟨min 1 (n.n x),max 1 (n.n z),lt_min one_pos (n.pos x),?_,?_⟩
  · intro y
    rcases le_total ‖y‖ 1 with h|h
    · exact (min_le_right _ _).trans (hx (mem_closedBall_zero_iff.mpr h))
    rw [n.exterior y h]
    exact min_le_left _ _
  intro y
  rcases le_total ‖y‖ 1 with h|h
  · exact (hz (mem_closedBall_zero_iff.mpr h)).trans (le_max_right _ _)
  rw [n.exterior y h]
  exact le_max_left _ _

theorem exists_orbit (hp : LinearPeano) {n : Medium} (hd : ContDiff ℝ 2 n.n) (x v : Plane) :
    ∃ z, solution n x v z := by
  obtain ⟨a,b,ha,hl,hu⟩ := point_bounds n
  have hc : ContDiff ℝ 1 n.n := hd.of_le (by norm_num)
  obtain ⟨C,hC⟩ := first_bounds ha hl hu (fun y hy => n.exterior y hy.le) hc
  let w := lift n.n (x,v)
  obtain ⟨X,P,hx,hw,hs⟩ := global_exists hp hC hc w.1 w.2
  let Z := fun t => (X t,P t)
  have hZ : actual n.n Z := hs
  have h₀ : Z 0 = w := Prod.ext hx hw
  refine ⟨project n.n ∘ Z,?_,?_⟩
  · rw [Function.comp_apply,h₀]
    exact project_lift n.pos (x,v)
  intro t
  obtain ⟨h₁,h₂⟩ := hZ.to_geodesic hC hc t
  rw [HourD.accel_eq] at h₂
  exact h₁.prodMk h₂

variable {c : ℝ}

def orbit (hp : LinearPeano) : OrbitFamily (Base c) :=
  fun a x v => Classical.choose (exists_orbit hp (info a).1 x v)

theorem solves (hp : LinearPeano) (a : Base c) (x v : Plane) :
    solution (read a) x v (orbit hp a x v) :=
  Classical.choose_spec (exists_orbit hp (info a).1 x v)

def track (hp : LinearPeano) (a : Base c) (p : PhaseState) : C(I,PhaseState) where
  toFun t := orbit hp a p.1 p.2 (t:ℝ)
  continuous_toFun :=
    (continuous_iff_continuousAt.mpr (fun t =>
      ((solves hp a p.1 p.2).2 t).continuousAt)).comp continuous_subtype_val

theorem track_cont (hp : LinearPeano) (hc : 0 < c) :
    Continuous (Function.uncurry (track hp (c:=c))) := by
  let G := fun p : Base c × PhaseState => orbit hp p.1 p.2.1 p.2.2
  let E := fun p : Base c × PhaseState => unitEnergy (read p.1) p.2
  have he : Continuous E := energy_cont c
  letI : TopologicalSpace.PseudoMetrizableSpace C(Plane,TwoJet) := inferInstance
  letI : FirstCountableTopology (Base c) :=
    TopologicalSpace.firstCountableTopology_induced (Base c) C(Plane,TwoJet) Subtype.val
  apply continuous_iff_seqContinuous.mpr
  intro X q ht
  let M := max ‖q.2.1‖ (E q) + 1
  let R := M + Real.sqrt (M / c)
  have hx : ‖q.2.1‖ < M := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ one_pos)
  have hv : E q < M := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ one_pos)
  have hb (p : Base c × PhaseState) (h₁ : ‖p.2.1‖ ≤ M) (h₂ : E p ≤ M) :
      ∀ t ∈ Icc (0:ℝ) 1, G p t ∈ closedBall 0 R :=
    phase_bound hc (info p.1).2.1 ((info p.1).1.differentiable (by norm_num))
      (solves hp p.1 p.2.1 p.2.2) h₁ h₂
  have hb' : ∀ᶠ i in atTop, ∀ t ∈ Icc (0:ℝ) 1, G (X i) t ∈ closedBall 0 R := by
    filter_upwards [ht.snd_nhds.fst_nhds.norm.eventually (gt_mem_nhds hx),
      (he.continuousAt.tendsto.comp ht).eventually (gt_mem_nhds hv)] with i hi hi'
    exact hb (X i) (le_of_lt hi) (le_of_lt hi')
  obtain ⟨K,hK⟩ := (field_c1 (info q.1).1).contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_closedBall (0:PhaseState) R) (isCompact_closedBall _ _)
  have h₀ : Tendsto (fun i => G (X i) 0) atTop (𝓝 (G q 0)) := by
    simp only [G,fun a x v => (solves hp a x v).1]
    exact ht.snd_nhds
  have hl := uniform_path_stability (x:=fun i => G (X i)) (y:=G q)
    (uniform_field ht.fst_nhds R) hK
    (fun i => (solves hp (X i).1 (X i).2.1 (X i).2.2).2)
    (solves hp q.1 q.2.1 q.2.2).2 hb' (hb q hx.le hv.le) h₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hl (ε/2) (half_pos hε)] with i hi
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  exact (ContinuousMap.dist_le (half_pos hε).le).mpr hi

#print axioms track_cont
end Helmholtz.Simple.Diff.Smoothing.Disk
end
