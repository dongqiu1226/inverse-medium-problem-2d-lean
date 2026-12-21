import PhysicalFrame

/-!
Lemma 2.1 and Appendix A, smooth case. The interval [-1,1] used by
the rounded maximum is fixed independently of the regularity constants
on a particular punctured disk. The power in the positive exponential
is chosen only after a compact annulus has been selected.
-/
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Frenet
namespace Helmholtz.Concentration.Shortening.Rounding

/-- A regular time slab of a smooth flow. Its angular charts use
the same X, m and P as the force equation. Functions outside the
closed slab may be arbitrary continuous extensions. -/
structure Slab (m : Fn) (P : ℝ → ℝ) (X : Family) (L : ℝ) (a k K : Scalar) : Prop where
  joint : Continuous (unpair k)
  ambient : Continuous (unpair K)
  periodic : ∀ s ∈ Icc 0 L, Function.Periodic (k s) 1
  timeCont : ∀ y ∈ Icc 0 1, Continuous (fun s => T k s y)
  spaceCont : ∀ s ∈ Icc 0 L, Continuous (U (U k) s)
  differentiable : ∀ s ∈ Ioc 0 L, ∀ y, DifferentiableAt ℝ (k s) y
  twice : ∀ s ∈ Ioc 0 L, ∀ y, DifferentiableAt ℝ (U k s) y
  charts : ∀ s ∈ Ioc 0 L, ∀ y : ℝ, ∃ θ : Scalar,
    Arc (chart m P X θ) (width P) a k s y ∧ (chart m P X θ).gaussian s y = K s y
  initial : ∀ y ∈ Icc 0 1, 0 < k 0 y

variable {m : Fn} {P : ℝ → ℝ} {X q : Family} {R t C E L : ℝ} {D : Domains}
  {a k K : Scalar} {p : Plane}

theorem Slab.cylinder (h : Slab m P X L a k K) :
    RegularCylinder L (width P) a k K := by
  refine ⟨h.joint,h.ambient,h.periodic,h.timeCont,h.spaceCont,h.differentiable,h.twice,?_⟩
  intro s hs y _
  obtain ⟨θ,hθ,hg⟩ := h.charts s hs y
  exact ⟨_,hθ,hg⟩

/-- Pointwise transversality needs only a lower bound on K on
this slab. No common curvature upper bound near extinction is used. -/
theorem Slab.positive (h : Slab m P X L a k K) (hl : 0 < L) (u : ℝ) : 0 < k L u := by
  have h₀ : Continuous (k 0) := h.joint.comp (continuous_const.prodMk continuous_id)
  have hn : (Icc (0:ℝ) 1).Nonempty := ⟨0,le_rfl,zero_le_one⟩
  obtain ⟨v,hv,hv'⟩ := isCompact_Icc.exists_isMinOn hn h₀.continuousOn
  have hc := h.initial v hv
  obtain ⟨z,_,hz⟩ := (cylinder_compact L).exists_isMinOn
    (cylinder_nonempty hl.le) h.ambient.continuousOn
  let B := -K z.1 z.2
  have hb : ∀ x ∈ Shortening.cylinder L, -B ≤ K x.1 x.2 := by
    intro x hx
    rw [show -B = K z.1 z.2 by unfold B; ring]
    exact hz hx
  have hi (x) (hx : x ∈ Icc 0 1) : k 0 v ≤ k 0 x := hv' hx
  have hs := h.cylinder.curvature_lower hl.le hc hi hb
  have ht : L ∈ Icc (0:ℝ) L := ⟨hl.le,le_rfl⟩
  have hq (x) (hx : x ∈ Icc 0 1) : k 0 v*Real.exp (-B*L) ≤ k L x :=
    hs (L,x) ⟨ht,hx⟩
  exact (mul_pos hc (Real.exp_pos _)).trans_le (periodic_lower (h.periodic L ht) hq u)

theorem Slab.force_pos (h : Slab m P X t a k K) (hm : Coefficient m C)
    {F V B : ℝ → Plane} (ha : Motion m R P X q t F V B) (ht : 0 < t) (s : ℝ) :
    0 < bend m (X t s) (F s) := by
  let u := s/P t
  have hp := ha.loop.period
  have hu : P t*u = s := by unfold u; field_simp
  obtain ⟨θ,hθ,_⟩ := h.charts t ⟨ht,le_rfl⟩ u
  have he := curvature_force ha hθ.here hm
  rw [hu] at he
  rw [he]
  exact pow_pos (h.positive ht _) _

/-- The open geometric problem is now the production of the
smooth shrinking family and its nested domains, with no arrival
function, positive Hessian or curvature propagation as a hypothesis. -/
structure SmoothFlow (m : Fn) (D : Domains) (p : Plane) (R E : ℝ)
    (P : ℝ → ℝ) (X q : Family) : Prop where
  nested : Nested D p E
  trace : Swept D E X
  smooth : ∀ t ∈ Ioo 0 E, ∀ u, ContDiffAt ℝ 2 (material P X) (t,u)
  motion : ∀ t ∈ Ioo 0 E, ∃ F V B, Motion m R P X q t F V B
  regular : ∀ t ∈ Ioo 0 E, ∃ a k K, Slab m P X t a k K

theorem SmoothFlow.arrival_charts (h : SmoothFlow m D p R E P X q)
    (hi : LocalInverse) (hm : Coefficient m C) :
    ShrinkingCharts m (arrival D E) (interior (D 0)) p E := by
  refine swept_charts (q := q) (R := R) hi hm h.nested h.trace h.smooth ?_
  intro t ht
  obtain ⟨F,V,B,h₀⟩ := h.motion t ht
  obtain ⟨a,k,K,h₁⟩ := h.regular t ht
  exact ⟨F,V,B,h₀,h₁.force_pos hm h₀ ht.1⟩

theorem smooth_potential (h : SmoothFlow m D p R E P X q)
    (hi : LocalInverse) (hm : Coefficient m C) {S : Set Plane} (hs : IsCompact S)
    (ho : S ⊆ interior (D 0)) (hp : p ∈ S) (hne : ∃ z ∈ S, z ≠ p) :
    ∃ (F : Fn) (δ : ℝ), 0 < δ ∧ ∀ x ∈ S, Positive m F δ x :=
  centered_potential hm hs hp hne isOpen_interior ho (h.arrival_charts hi hm)

/-- If the final point is outside the target, include it in the
compact set during the construction, then restrict back to S. -/
theorem potential_on_target (h : SmoothFlow m D p R E P X q)
    (hi : LocalInverse) (hm : Coefficient m C) {S : Set Plane} (hs : IsCompact S)
    (ho : S ⊆ interior (D 0)) (hne : ∃ z ∈ S, z ≠ p) :
    ∃ (F : Fn) (δ : ℝ), 0 < δ ∧ ∀ x ∈ S, Positive m F δ x := by
  have ht := h.nested.lifetime
  have hp : p ∈ interior (D 0) :=
    h.nested.inclusion 0 ⟨le_rfl,ht.le⟩ E ⟨ht.le,le_rfl⟩ ht (by simp [h.nested.point])
  have ho' : insert p S ⊆ interior (D 0) := insert_subset hp ho
  obtain ⟨z,hz,hn⟩ := hne
  obtain ⟨F,δ,hδ,hF⟩ := smooth_potential h hi hm (hs.insert p) ho'
    (mem_insert _ _) ⟨z,mem_insert_of_mem _ hz,hn⟩
  exact ⟨F,δ,hδ,fun x hx => hF x (mem_insert_of_mem _ hx)⟩

#print axioms Slab.cylinder
#print axioms Slab.positive
#print axioms Slab.force_pos
#print axioms SmoothFlow.arrival_charts
#print axioms smooth_potential
#print axioms potential_on_target

end Helmholtz.Concentration.Shortening.Rounding
end
