import FinishB1Phase

/-! The local shooting inverse with the C⁴ coefficient as an extra
variable. The inverse is determined by the derivative at one physical
ray. For nearby simple media the branch agrees with the chosen global
connecting orbit by uniqueness, not by any continuity assumption. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Set Filter Metric MeasureTheory
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Interfaces.RayForms.OpticalPath (Path)
open Helmholtz.P1S5Polar (Joint)
open Helmholtz.Convexity (solution)
open Flow (openPairs open_pairs valid)
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

def shoot (n : Medium) (p : PhaseState) := (traceRay n p.1 p.2 1).1

variable {n : Medium} {u : Model} {R : ℝ} {p : Joint} {b : Floor}

theorem shoot_rescale (hd : SimpleDisc n R) (x v : Plane) (t : ℝ) :
    shoot n (x,t • v) = (traceRay n x v t).1 := by
  have he := traceRay_unique hd.2.1 (scale_orbit (solution_all hd x v) t)
  change (traceRay n x (t • v) 1).1 = _
  rw [he,rescaleOrbit,mul_one]

theorem shoot_val (hv : ValidPair n R p.1 p.2) :
    shoot n (p.1,velocity n p.1 p.2) = p.2 := by
  unfold shoot
  rw [traceRay_unique hv.simple.2.1 hv.sol]
  exact hv.stop

theorem shoot_regular (hv : ValidPair n R p.1 p.2) :
    Function.Bijective (fderiv ℝ (fun v => shoot n (p.1,v)) (velocity n p.1 p.2)) := by
  obtain ⟨F,E,hf,_,_,hd⟩ := hv.simple.2.2 p.1 (mem_closedBall_zero_iff.mpr hv.left)
  have he : (fun w => shoot n (p.1,w)) = E := by
    funext w
    exact (congrArg (fun z : Orbit => (z 1).1)
      (traceRay_unique hv.simple.2.1 (hf w).1)).trans (hf w).2.2.symm
  rw [he]
  apply (hd _ ?_).2
  intro t ht
  rw [← (hf _).2.1 _ hv.sol]
  exact hv.inside ht

theorem shoot_uniq (hd : SimpleDisc n R) (hp : p ∈ openPairs R) {v : Plane}
    (he : shoot n (p.1,v) = p.2) : velocity n p.1 p.2 = v := by
  have hu := (valid hd hp).eq (solution_all hd p.1 v) he
  rw [velocity,hu,(solution_all hd p.1 v).1]

theorem local_shoot (hu : b.agrees u n) (hd : SimpleDisc n R) (q : PhaseState) :
    ∃ E : Initial → Plane, ContDiffAt ℝ 3 E (u,q) ∧
      ∀ᶠ z in 𝓝 (u,q), ∀ m : Medium, SimpleDisc m R → b.agrees z.1 m →
        E z = shoot m z.2 := by
  obtain ⟨W,hW,h⟩ := b.local_flow hu hd q
  refine ⟨OpticalPath.endpoint ∘ W,OpticalPath.endpoint.contDiff.contDiffAt.comp _ hW,?_⟩
  filter_upwards [h] with z hz
  intro m d hm
  rw [Function.comp_apply,hz _ d hm] <;> rfl

def vel (n : Medium) : Joint → Plane := Function.uncurry (velocity n)

theorem local_velocity (hu : b.agrees u n) (hd : SimpleDisc n R)
    (hp : p ∈ openPairs R) :
    ∃ V : Model × Joint → Plane, ContDiffAt ℝ 3 V (u,p) ∧
      ∀ᶠ z in 𝓝 (u,p), ∀ m : Medium, SimpleDisc m R → b.agrees z.1 m →
        V z = vel m z.2 := by
  let v := vel n p
  obtain ⟨E,hE,h⟩ := local_shoot hu hd (p.1,v)
  let q := (u,p)
  let G : (Model × Joint) × Plane → Initial := fun z => (z.1.1,z.1.2.1,z.2)
  let F : (Model × Joint) × Plane → Plane := fun z => E (G z) - z.1.2.2
  have hg : ContDiff ℝ 3 G := by unfold G; fun_prop
  have hc : ContDiffAt ℝ 3 F (q,v) :=
    (hE.comp (q,v) hg.contDiffAt).sub ((contDiff_snd.comp
      (contDiff_snd.comp contDiff_fst)).contDiffAt)
  have hv := valid hd hp
  have hz₀ : F (q,v) = 0 :=
    sub_eq_zero.mpr ((h.self_of_nhds n hd hu).trans (shoot_val hv))
  have hn : (3:ℕ∞ω) ≠ 0 := by norm_num
  let g := fun w => E (u,p.1,w)
  have he : g =ᶠ[𝓝 v] fun w => shoot n (p.1,w) := by
    have ht : Tendsto (fun w => (u,p.1,w)) (𝓝 v) (𝓝 (u,p.1,v)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
    exact (ht.eventually h).mono (fun _ hw => hw n hd hu)
  have hh : Function.Bijective (fderiv ℝ g v) := by
    rw [he.fderiv_eq]
    exact shoot_regular hv
  have hdg : DifferentiableAt ℝ g v :=
    (hE.differentiableAt hn).comp v ((differentiableAt_const u).prodMk
      ((differentiableAt_const p.1).prodMk differentiableAt_id))
  have hw := (hc.differentiableAt hn).hasFDerivAt.comp v
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) q v)
  have hi : (fderiv ℝ F (q,v) ∘L ContinuousLinearMap.inr ℝ (Model × Joint) Plane).IsInvertible :=
    ⟨(LinearEquiv.ofBijective (fderiv ℝ g v).toLinearMap hh).toContinuousLinearEquiv,
     (hdg.hasFDerivAt.sub_const p.2).unique hw⟩
  let V := hc.implicitFunction hn hi
  have hV := hc.contDiffAt_implicitFunction hn hi
  have ht : Tendsto (fun z => G (z,V z)) (𝓝 q) (𝓝 (u,p.1,v)) := by
    have hq : V q = v := hc.implicitFunction_apply_self hn hi
    have ht' : Tendsto V (𝓝 q) (𝓝 v) := by
      rw [← hq]
      exact hV.continuousAt.tendsto
    exact (hg.continuous.tendsto (q,v)).comp (tendsto_id.prodMk_nhds ht')
  refine ⟨V,hV,?_⟩
  filter_upwards [hc.eventually_apply_implicitFunction hn hi,ht.eventually h,
    (continuous_snd.tendsto q).eventually ((open_pairs _).mem_nhds hp)] with z hz he' hp'
  intro m d hm
  have hq : E (G (z,V z)) = z.2.2 := sub_eq_zero.mp (hz.trans hz₀)
  exact (shoot_uniq d hp' ((he' m d hm).symm.trans hq)).symm

#print axioms local_velocity
end Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
end
