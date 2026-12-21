import HourBReturn
import GeWKBSourceCoordinates

/-! The final exterior segment of an optical fan is straight. Choosing the
last visit to the viewer's disk also covers rays which never meet the
inhomogeneity. The gradient and transport identities are then consequences
of the same local polar representatives. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect
open Helmholtz.Data (Medium Plane)
open Helmholtz.Concentration.BTwo (grad)
open Helmholtz.Concentration.BTwo.Ge (NearC)
open Helmholtz.Paper.WKB
open Helmholtz.Simple.OpticalWKB (radial angular flat)
open MeasureTheory Set Filter Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 2300000

variable {n : Medium} {p : Beam} {y z : Plane} {X : ChartMap}
    {L r T u θ : ℝ}

theorem last_visit (h : GeodesicSegment n.n X u θ) (hu : 0 ≤ u)
    (h₀ : ‖X 0 θ‖ ≤ L) (h₁ : L < ‖X u θ‖) :
    ∃ v ∈ Ico (0:ℝ) u, ‖X v θ‖ ≤ L ∧ ∀ w ∈ Ioo v u, L < ‖X w θ‖ := by
  let S := Icc (0:ℝ) u
  let f := fun t : S ↦ ‖X t θ‖
  have hc : Continuous f := continuousOn_iff_continuous_restrict.mp h.position_cont.norm
  have hk : IsCompact {t : S | f t ≤ L} := (isClosed_le hc continuous_const).isCompact
  have he : {t : S | f t ≤ L}.Nonempty := ⟨⟨0,le_rfl,hu⟩,h₀⟩
  obtain ⟨v,hv,hm⟩ := hk.exists_isMaxOn he
    (continuous_subtype_val.continuousOn : ContinuousOn (fun t : S ↦ (t:ℝ)) _)
  have hh : ‖X v θ‖ ≤ L := hv
  have h₃ : (v:ℝ) < u := lt_of_le_of_ne v.property.2 (by
    intro ht
    rw [ht] at hh
    exact h₁.not_ge hh)
  refine ⟨v,⟨v.property.1,h₃⟩,hh,?_⟩
  intro w hw
  by_contra! hz
  let q : S := ⟨w,v.property.1.trans hw.1.le,hw.2.le⟩
  exact hw.1.not_ge (hm (show q ∈ {t : S | f t ≤ L} from hz))

theorem final_leg (h : GeodesicSegment n.n X u θ) (hu : 0 ≤ u)
    (hL : 1 ≤ L) (h₀ : ‖X 0 θ‖ ≤ L) (h₁ : L < ‖X u θ‖) :
    ∃ w : Plane, ‖w‖ ≤ L ∧ ∃ t : ℝ, 0 < t ∧
      X u θ = w + t • momentumField n.n X u θ := by
  obtain ⟨v,hv,hv',hh⟩ := last_visit h hu h₀ h₁
  have he : FlatOutside n.n := n.exterior
  have hc (w : ℝ) (hw : w ∈ Ioo v u) :
      momentumField n.n X u θ = momentumField n.n X w θ := by
    have hs : Icc w u ⊆ Icc (0:ℝ) u := Icc_subset_Icc (hv.1.trans hw.1.le) le_rfl
    have hd (a : ℝ) (ha : a ∈ Ioo w u) :
        HasDerivAt (fun z ↦ momentumField n.n X z θ) 0 a := by
      have h' := (h.2 a (hs (Ioo_subset_Icc_self ha))).2.2.2.2
      unfold EulerAt at h'
      rwa [he.zero (hL.trans_lt (hh a ⟨hw.1.trans ha.1,ha.2⟩)),smul_zero] at h'
    simpa using path_affine hw.2.le (h.momentum_cont.mono hs) hd
  refine ⟨X v θ,hv',u-v,sub_pos.mpr hv.2,?_⟩
  apply path_affine hv.2.le (h.position_cont.mono (Icc_subset_Icc hv.1 le_rfl))
  intro w hw
  rw [hc w hw,momentumField,he _ (hL.trans (hh w hw).le),one_smul]
  exact (horizontal (H:=X)
    (h.2 w ⟨hv.1.trans hw.1.le,hw.2.le⟩).1.1.self_of_nhds).differentiableAt.hasDerivAt

structure PolarBeam (p : Beam) (n : Medium) (y : Plane) (X : ChartMap)
    (T r u θ : ℝ) : Prop where
  fan : Fan n.n X y T
  start : r ∈ Ioc (0:ℝ) u
  endTime : u < T
  clear : 1+r < ‖y‖
  nonzero : ∀ t ∈ Icc r u, angular X t θ ≠ 0
  chart : ∀ t ∈ Icc r u, ChartC 4 X t θ
  index : ∀ t ∈ Icc r u, NearC 3 n.n (X t θ)
  phase : LocalC p.φ (X u θ)
  lead : LocalC p.a (X u θ)
  velocity : p.Y (X u θ) = grad p.φ (X u θ)
  travel : Coincide (polarValue X p.φ) flat u θ
  first : Coincide (polarValue X p.a) (principal (angularDensity n.n X)) u θ
  second : Coincide (polarValue X p.b) (secondary (angularDensity n.n X) r) u θ

theorem PolarBeam.identities (h : PolarBeam p n y X T r u θ) :
    let z := X u θ
    p.Y z = momentumField n.n X u θ ∧ ‖p.Y z‖^2 = n.n z ∧
    transfer p.Y (laplace p.φ z) p.a z = 0 ∧
    transfer p.Y (laplace p.φ z) p.b z = -laplace p.a z := by
  have ht := h.fan.window ⟨h.start.1.trans_le h.start.2,h.endTime⟩ θ
  have hp := h.fan.positive n.exterior h.start h.endTime h.clear h.nonzero
  obtain ⟨hy,he⟩ := phase_gradient ht.chart hp ht.speed h.phase.toSmooth h.travel
  have hf := (h.fan.regular n.exterior h.start h.endTime h.clear h.nonzero h.chart h.index).2.2
  have hv := h.velocity.trans hy
  exact ⟨hv,by rw [h.velocity]; exact he,
    wkb_transfer ht.chart hp ht.speed hv h.phase.toSmooth h.travel h.lead.toSmooth
      (p.smooth.differentiable (by simp) _) h.first h.second hf⟩

theorem PolarBeam.outer (h : PolarBeam p n y X T r u θ)
    (hL : 1 ≤ L) (hy : ‖y‖ ≤ L) (hz : L < ‖X u θ‖) : OuterRay p (X u θ) L := by
  obtain ⟨hv,he,_⟩ := h.identities
  rw [n.exterior _ (hL.trans hz.le)] at he
  have hu := (h.start.1.trans_le h.start.2).le
  have hh := h.fan.restrict h.endTime.le θ
  refine ⟨h.phase,h.velocity,by nlinarith [norm_nonneg (p.Y (X u θ))],?_⟩
  rw [hv]
  exact final_leg hh.1 hu hL (hh.2.1.symm ▸ hy) hz

#print axioms final_leg
#print axioms PolarBeam.identities
#print axioms PolarBeam.outer
end Helmholtz.Simple.Upper.Defect
end
