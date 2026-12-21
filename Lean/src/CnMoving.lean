import CnAxes

/-!
Appendix A. Frenet identities in a single local smooth branch of the polar angle. No global lift around the circle is used.
-/
noncomputable section
open Set Filter
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Frenet
namespace Helmholtz.Concentration.Shortening.Rounding.Evolution

variable {m : Fn} {P : ℝ → ℝ} {Y : Family} {I : Set ℝ} {C t u : ℝ}

def PhaseAt (θ : Scalar) (f : Family) (z : Axes) :=
  Real.cos (unpair θ z) = joint f z 0 ∧ Real.sin (unpair θ z) = joint f z 1

theorem frame_motion (hs : ContDiff ℝ ∞ m) (hm : Coefficient m C)
    (h : Classical I Y) (g : ShorteningLaw m I Y P) (ht : t ∈ I) (ho : I ∈ 𝓝 t)
    {θ k : Scalar} (hθ : smoothNear θ (t,u))
    (hp : ∀ᶠ z in 𝓝 (t,u), PhaseAt θ (direction m P Y) z)
    (hk : unpair k =ᶠ[𝓝 (t,u)] unpair (curvature m P Y)) :
    Moving (chart m P (coordinates P Y) θ) (width P) (slip m P Y) k t u := by
  have ha : smoothNear (slip m P Y) (t,u) := by
    filter_upwards [(continuous_fst.continuousAt (x := (t,u))).preimage_mem_nhds ho] with z hz
    exact (speeds_smooth hs hm h g hz z.2).1
  have hb : smoothNear (curvature m P Y) (t,u) := by
    filter_upwards [(continuous_fst.continuousAt (x := (t,u))).preimage_mem_nhds ho] with z hz
    exact (speeds_smooth hs hm h g hz z.2).2
  have hv : ContinuousAt (fun v => (t,v)) u := continuousAt_const.prodMk continuousAt_id
  have hw : ContinuousAt (fun s => (s,u)) t := continuousAt_id.prodMk continuousAt_const
  have hx : ∀ᶠ v in 𝓝 u, Real.cos (θ t v) = direction m P Y t v 0 ∧
      Real.sin (θ t v) = direction m P Y t v 1 := hv.eventually hp
  have hy : ∀ᶠ s in 𝓝 t, Real.cos (θ s u) = direction m P Y s u 0 ∧
      Real.sin (θ s u) = direction m P Y s u 1 := hw.eventually hp
  have he : k t =ᶠ[𝓝 u] curvature m P Y t := hv.eventually hk
  refine ⟨(axis_smooth h g ht ho u 0).twice,(axis_smooth h g ht ho u 1).twice,
    hθ.twice,(lambda_smooth hs hm _ _).twice,mul_pos (by norm_num) (g.positive _ ht),
    ((g.smooth _ ht).differentiableAt (by norm_num)).const_mul 2,
    ha.once,(hb.transfer hk).once,?_,?_,?_,?_,?_⟩
  · filter_upwards [ho,hy] with s hs' hq
    change (chart m P (coordinates P Y) θ).scale s u * U (axis P Y 0) s u =
      width P s * Real.cos (θ s u)
    rw [chart_scale g hs',axis_U h g hs',hq.1,scale_tangent g hs']
  · filter_upwards [ho,hy] with s hs' hq
    change (chart m P (coordinates P Y) θ).scale s u * U (axis P Y 1) s u =
      width P s * Real.sin (θ s u)
    rw [chart_scale g hs',axis_U h g hs',hq.2,scale_tangent g hs']
  · filter_upwards [hx,he] with v hq he'
    change (chart m P (coordinates P Y) θ).scale t v * T (axis P Y 0) t v =
      slip m P Y t v * Real.cos (θ t v) - k t v * Real.sin (θ t v)
    rw [chart_scale g ht,axis_T h g ht ho,hq.1,hq.2,he']
    exact (scale_velocity hm g ht v).1
  · filter_upwards [hx,he] with v hq he'
    change (chart m P (coordinates P Y) θ).scale t v * T (axis P Y 1) t v =
      slip m P Y t v * Real.sin (θ t v) + k t v * Real.cos (θ t v)
    rw [chart_scale g ht,axis_T h g ht ho,hq.1,hq.2,he']
    exact (scale_velocity hm g ht v).2
  · rw [chart_omega hm h g ht ho,← sub_eq_add_neg,he.self_of_nhds]
    exact angle_curvature hs hm h g ht hθ.once hx

theorem arc_exists (hs : ContDiff ℝ ∞ m) (hm : Coefficient m C)
    (h : Classical I Y) (g : ShorteningLaw m I Y P) (ht : t ∈ I) (ho : I ∈ 𝓝 t)
    {k : Scalar} (hk : unpair k =ᶠ[𝓝 (t,u)] unpair (curvature m P Y))
    (hd : DifferentiableAt ℝ (U k t) u) :
    ∃ θ : Scalar, Arc (chart m P (coordinates P Y) θ) (width P) (slip m P Y) k t u := by
  have hi : ∀ᶠ z in 𝓝 (t,u), z.1 ∈ I :=
    (continuous_fst.continuousAt (x := (t,u))).preimage_mem_nhds ho
  have hp : ∀ᶠ z in 𝓝 (t,u), ContDiffAt ℝ ∞ (joint (direction m P Y)) z := by
    filter_upwards [hi] with z hz
    exact direction_smooth hs hm h g hz z.2
  obtain ⟨θ,hθ,he⟩ := local_angle hp (hi.mono (fun z hz => unit_dir hm g hz z.2))
  have hall : ∀ᶠ z in 𝓝 (t,u), Moving (chart m P (coordinates P Y) θ)
      (width P) (slip m P Y) k z.1 z.2 := by
    have hi' : ∀ᶠ z in 𝓝 (t,u), I ∈ 𝓝 z.1 :=
      (continuous_fst.continuousAt (x := (t,u))).eventually (eventually_eventually_nhds.mpr ho)
    filter_upwards [hi,hi',eventually_eventually_nhds.mpr hθ,eventually_eventually_nhds.mpr he,
      eventually_eventually_nhds.mpr hk] with z hz ho' hθ' he' hk'
    exact frame_motion hs hm h g hz ho' hθ' he' hk'
  have hv : ContinuousAt (fun v => (t,v)) u := continuousAt_const.prodMk continuousAt_id
  have hw : ContinuousAt (fun s => (s,u)) t := continuousAt_id.prodMk continuousAt_const
  exact ⟨θ,hv.eventually hall,(hw.eventually hall).mono (fun _ h₁ => h₁.curvature),hd⟩

#print axioms frame_motion
#print axioms arc_exists

end Helmholtz.Concentration.Shortening.Rounding.Evolution
end
