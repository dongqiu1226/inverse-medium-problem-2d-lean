import FinishB4Shooting

/-! Openness of escape together with a local bound on every possible
shooting velocity. Compactness is used only on the Euclidean sphere.
The time parameter may vary with the direction. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Smoothing.Disk
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayForms Helmholtz.Convexity
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 512
variable {c R : ℝ} {a : Base c} {x y : Plane}

theorem unique (hp : LinearPeano) (a : Base c) {x v : Plane} {z : ℝ → PhaseState}
    (hz : solution (read a) x v z) : z = orbit hp a x v :=
  phase_uniqueness (info a).1 hz.2 (solves hp a x v).2 (hz.1.trans (solves hp a x v).1.symm)

theorem scaled (hp : LinearPeano) (a : Base c) (x v : Plane) (t : ℝ) :
    exponential (orbit hp) a x (t • v) = (orbit hp a x v t).1 := by
  have he := unique hp a (scale_orbit (solves hp a x v) t)
  rw [exponential,← he,rescaleOrbit,mul_one]

theorem exit_at (hp : LinearPeano) (h : SimpleDisc (read a) R)
    (hx : x ∈ closedBall 0 R) (v : Plane) (hv : v ∈ sphere 0 1) :
    ∃ t : ℝ, 0 < t ∧ R < ‖exponential (orbit hp) a x (t • v)‖ := by
  obtain ⟨F,E,hF,he,_⟩ := h.2.2 x hx
  have hne : v ≠ 0 := by
    intro hz
    simp [hz] at hv
  obtain ⟨t,ht,hex⟩ := he v hne
  exact ⟨t,ht,by rw [scaled,← unique hp a (hF v).1]; exact hex⟩

def bound (R : ℝ) (p : Endpoints (Base c)) := max R (max ‖p.2.1‖ ‖p.2.2‖)

def Depart (hp : LinearPeano) (R T : ℝ) (p : Endpoints (Base c)) :=
  ∀ v ∈ sphere (0:Plane) 1, ∃ t : ℝ, 0 < t ∧ t ≤ T ∧
    bound R p < ‖exponential (orbit hp) p.1 p.2.1 (t • v)‖

theorem local_escape (hp : LinearPeano) (hc : 0 < c) (h : SimpleDisc (read a) R)
    (hx : x ∈ closedBall 0 R) (hy : y ∈ closedBall 0 R) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ p in 𝓝 (a,x,y), Depart hp R T p := by
  classical
  let V (t : Ioi (0:ℝ)) := {v : Plane | R < ‖exponential (orbit hp) a x (t.val • v)‖}
  have ho (t : Ioi (0:ℝ)) : IsOpen (V t) := by
    have hm : Continuous (fun v : Plane => (a,x,t.val • v)) := by fun_prop
    exact isOpen_lt continuous_const ((exp_cont hp hc).comp hm).norm
  have hv : sphere (0:Plane) 1 ⊆ ⋃ t, V t := by
    intro v hmem
    obtain ⟨t,ht,he⟩ := exit_at hp h hx v hmem
    exact mem_iUnion.mpr ⟨⟨t,ht⟩,he⟩
  obtain ⟨s,hs⟩ := (isCompact_sphere _ _).elim_finite_subcover V ho hv
  let T := 1 + ∑ t ∈ s, t.val
  have hn : ∀ t ∈ s, 0 ≤ t.val := fun t _ => le_of_lt t.property
  have ht : 0 < T := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg hn)
  let W (t : Ioi (0:ℝ)) := {z : Endpoints (Base c) × Plane |
    bound R z.1 < ‖exponential (orbit hp) z.1.1 z.1.2.1 (t.val • z.2)‖}
  have hW (t : Ioi (0:ℝ)) : IsOpen (W t) := by
    have hm : Continuous (fun z : Endpoints (Base c) × Plane => (z.1.1,z.1.2.1,t.val • z.2)) :=
      by fun_prop
    have hb : Continuous (fun z : Endpoints (Base c) × Plane => bound R z.1) := by
      unfold bound
      fun_prop
    exact isOpen_lt hb ((exp_cont hp hc).comp hm).norm
  have hU : IsOpen (⋃ t ∈ s, W t) := isOpen_iUnion (fun t => isOpen_iUnion fun _ => hW t)
  have hsub : ({(a,x,y)} : Set (Endpoints (Base c))) ×ˢ sphere 0 1 ⊆ ⋃ t ∈ s, W t := by
    rintro ⟨p,v⟩ ⟨hp',hv'⟩
    change p = (a,x,y) at hp'
    subst p
    obtain ⟨t,hm⟩ := mem_iUnion.mp (hs hv')
    obtain ⟨ht',he⟩ := mem_iUnion.mp hm
    refine mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨ht',?_⟩⟩
    have hb : bound R (a,x,y) ≤ R := max_le le_rfl (max_le
      (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy))
    exact hb.trans_lt he
  obtain ⟨P,U,hP,_,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) hU hsub
  refine ⟨T,ht,?_⟩
  filter_upwards [hP.mem_nhds (h₁ (mem_singleton _))] with p hp'
  intro v hv'
  have hm : (p,v) ∈ ⋃ t ∈ s, W t := h₃ ⟨hp',h₂ hv'⟩
  obtain ⟨t,ht'⟩ := mem_iUnion.mp hm
  obtain ⟨hmem,he⟩ := mem_iUnion.mp ht'
  exact ⟨t.val,t.property,(Finset.single_le_sum hn hmem).trans
    (le_add_of_nonneg_left zero_le_one),he⟩

#print axioms local_escape
end Helmholtz.Simple.Diff.Smoothing.Disk
end
