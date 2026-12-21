import FinishB1Joint
import NextB1Fan

/-! All single-metric constructions also apply to a perturbed medium.
No embedding of a perturbed metric in the original compact family is
made. Dependence on affine time on the entire real line follows from
rescaling the initial velocity. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Set Filter Metric MeasureTheory
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Polar (Joint)
open Flow (openPairs open_pairs valid)
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

variable {n : Medium} {R : ℝ} {u : Model} {b : Floor}

theorem floor_exists (n : Medium) : ∃ b : Floor, ∀ x, 2*b.d ≤ n.n x := by
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:Plane) 1).exists_isMinOn
    ⟨0,mem_closedBall_self zero_le_one⟩ n.cont.continuousOn
  let c := min 1 (n.n x)
  have hc : 0 < c := lt_min one_pos (n.pos _)
  refine ⟨⟨c/2,half_pos hc⟩,?_⟩
  intro y
  change 2*(c/2) ≤ n.n y
  rw [show 2*(c/2) = c by ring]
  rcases le_or_gt ‖y‖ 1 with hy|hy
  · exact (min_le_right _ _).trans (hx (mem_closedBall_zero_iff.mpr hy))
  rw [n.exterior _ hy.le]
  exact min_le_left _ _

theorem agrees_exists (hn : ContDiff ℝ 4 n.n) : ∃ f : Floor, f.agrees (code n hn) n := by
  obtain ⟨f,hf⟩ := floor_exists n
  exact ⟨f,f.agrees_code hn (fun x => by linarith [hf x,f.pos])⟩

theorem shoot_smooth (hd : SimpleDisc n R) (hn : ContDiff ℝ 4 n.n) :
    ContDiff ℝ 3 (shoot n) := by
  obtain ⟨f,hf⟩ := agrees_exists hn
  apply contDiff_iff_contDiffAt.mpr
  intro p
  obtain ⟨E,hE,h⟩ := local_shoot hf hd p
  have he : ContDiffAt ℝ 3 (fun x => E (code n hn,x)) p :=
    hE.comp p (contDiffAt_const.prodMk contDiffAt_id)
  apply he.congr_of_eventuallyEq
  have ht : Tendsto (fun x => (code n hn,x)) (𝓝 p) (𝓝 (code n hn,p)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (ht.eventually h).mono fun _ hx => (hx n hd hf).symm

theorem velocity_smooth (hd : SimpleDisc n R) (hn : ContDiff ℝ 4 n.n)
    {p : Joint} (hp : p ∈ openPairs R) : ContDiffAt ℝ 3 (vel n) p := by
  obtain ⟨f,hf⟩ := agrees_exists hn
  obtain ⟨V,hV,h⟩ := local_velocity hf hd hp
  have he : ContDiffAt ℝ 3 (fun x => V (code n hn,x)) p :=
    hV.comp p (contDiffAt_const.prodMk contDiffAt_id)
  apply he.congr_of_eventuallyEq
  have ht : Tendsto (fun x => (code n hn,x)) (𝓝 p) (𝓝 (code n hn,p)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (ht.eventually h).mono fun _ hx => (hx n hd hf).symm

theorem actual_path (hd : SimpleDisc n R) {p : Joint} (hp : p ∈ openPairs R) (t : ℝ) :
    path n p.1 p.2 t = shoot n (p.1,t • vel n p) := by
  erw [shoot_rescale hd,traceRay_unique hd.2.1 (valid hd hp).sol] <;> rfl

theorem smooth (hd : SimpleDisc n R) (hn : ContDiff ℝ 4 n.n) : SmoothDisk n R := by
  refine ⟨hd,fun _ hp => velocity_smooth hd hn hp,?_⟩
  intro q hq
  have h : ContDiffAt ℝ 3 (fun w : Joint × ℝ =>
      shoot n (w.1.1,w.2 • vel n w.1)) q :=
    (shoot_smooth hd hn).contDiffAt.comp q
      ((contDiffAt_fst.comp q contDiffAt_fst).prodMk
        (contDiffAt_snd.smul ((velocity_smooth hd hn hq).comp q contDiffAt_fst)))
  apply h.congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto q).eventually ((open_pairs R).mem_nhds hq)]
    with w hw
  exact actual_path hd hw w.2

open Helmholtz.Simple.PhaseLift.Single (boundaryPoint)

theorem lap (hd : SimpleDisc n R) (hn : ContDiff ℝ 4 n.n) {r : ℝ}
    (hr : 1 < r) (hR : r < R) : LapRate r n (rate r n) := by
  have h := smooth hd hn
  have a := h.chart hr hR
  refine ⟨a.incoming,?_⟩
  intro s t he
  rw [rate,if_neg he]
  apply neg_pos.mpr
  apply (a.nonpos he).lt_of_ne
  refine h.nondegenerate hr hR he (fun w => shoot n (boundaryPoint r s,w))
    (((shoot_smooth hd hn).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by norm_num)) ?_
  intro w Z hZ
  exact congrArg (fun p : Orbit => (p 1).1) (traceRay_unique hd.2.1 hZ)

#print axioms smooth
#print axioms lap
end Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
end
