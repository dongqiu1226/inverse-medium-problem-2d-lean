import FinishB2Equation

/-! Invert the linearized two-point system at a true orbit. With
zero initial variation the Volterra problem gives the correction to
the path. Its terminal position is then corrected by varying the
launch velocity. Finally the weight equation is triangular. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation.PencilLine
open Helmholtz.Data (Medium energyError Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Helmholtz.P1S5Prior
open Helmholtz.P1S5Polar (Joint)
open Helmholtz.Interfaces.RayForms.OpticalPath (Path liftPhase)
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 1536
attribute [local instance] modelGroup modelSpace
local instance : NormedAddCommGroup Body := inferInstance
local instance : NormedSpace ℝ Body := inferInstance
local instance : NormedAddCommGroup Stream := inferInstance
local instance : NormedSpace ℝ Stream := inferInstance
local instance : NormedAddCommGroup Node := inferInstance
local instance : NormedSpace ℝ Node := inferInstance
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

variable (f : Floor) (s : Survey) {u : Model} {n : Medium} {R : ℝ}
  {p : Joint} {x : Body} {v : Plane} {w : Path}

def L (z : Node) : Body →L[ℝ] Body :=
  fderiv ℝ (block f s) z ∘L ContinuousLinearMap.inr ℝ Model Body

def T (z : Node) : Stream →L[ℝ] Body :=
  fderiv ℝ (residual f s) (pack z) ∘L ContinuousLinearMap.inl ℝ Stream Body

theorem L_smooth : ContDiff ℝ 2 (L f s) :=
  ((block_smooth f s).fderiv_right (by norm_num : (2:ℕ∞ω)+1 ≤ 3)).clm_comp contDiff_const

theorem T_smooth : ContDiff ℝ 2 (T f s) :=
  ((((residual_smooth f s).fderiv_right (by norm_num : (2:ℕ∞ω)+1 ≤ 3)).comp
    (pack_smooth.of_le (by norm_num))).clm_comp contDiff_const)

theorem block_deriv (z : Node) (d : Model) (h : Body) :
    fderiv ℝ (block f s) z (d,h) =
      T f s z (fixed d z.2) + L f s z h := by
  rw [show (d,h) = (d,(0:Body)) + ((0:Model),h) by simp,map_add]
  refine congrArg₂ (· + ·) ?_ rfl
  have hd := ((residual_smooth f s).differentiable (by norm_num) (pack z)).hasFDerivAt
  have hg := ((probe_smooth.differentiable (by norm_num) z).hasFDerivAt.prodMk
    (ContinuousLinearMap.snd ℝ Model Body).hasFDerivAt)
  rw [show fderiv ℝ (block f s) z = _ from (hd.comp z hg).fderiv]
  change fderiv ℝ (residual f s) (pack z) (fderiv ℝ probe z (d,0),0) = _
  rw [show fderiv ℝ probe z (d,0) = _ from probe_first z.1 d z.2] <;> rfl

def Q (u : Model) (w : Path) := f.equation ((u,0),w)

theorem Q_smooth (u : Model) : ContDiff ℝ 3 (Q f u) :=
  f.equation_smooth.comp (contDiff_const.prodMk contDiff_id)

theorem Q_regular (hu : f.agrees u n) (hd : SimpleDisc n R) (w : Path) :
    (fderiv ℝ (Q f u) w).IsInvertible := by
  have h := (f.equation_smooth.differentiable (by norm_num) ((u,0),w)).hasFDerivAt.comp w
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) (u,(0:PhaseState)) w)
  rw [show fderiv ℝ (Q f u) w = _ from h.fderiv]
  exact f.equation_regular hu hd 0 w

def J : Plane →L[ℝ] Path := liftPhase.comp (ContinuousLinearMap.inr ℝ Plane Plane)

theorem Q_sub (u : Model) (v : Plane) (w : Path) :
    f.equation ((u,0,v),w) = Q f u w - J v := by
  unfold Q Floor.equation
  rw [map_zero,sub_zero] <;> rfl

theorem tangent (hu : f.agrees u n) (hd : SimpleDisc n R) (hp : p ∈ Flow.openPairs R) :
    ∃ H : Plane →L[ℝ] Path,
      (∀ dv, fderiv ℝ (Q f u) (joined hd p) (H dv) = J dv) ∧
      Function.Bijective (OpticalPath.endpoint ∘L H) := by
  let v := vel n p
  let W : Plane → Path := fun r => track hd (p.1,r)
  have hw : DifferentiableAt ℝ W v := by
    obtain ⟨U,hU,h⟩ := f.local_flow hu hd (p.1,v)
    let g : Plane → Pencil.Initial := fun r => (u,p.1,r)
    have hg : Differentiable ℝ g :=
      (differentiable_const u).prodMk ((differentiable_const p.1).prodMk differentiable_id)
    apply ((hU.differentiableAt (by norm_num)).comp v (hg v)).congr_of_eventuallyEq
    exact (((hg v).continuousAt.tendsto.eventually h).mono
      (fun _ hh => (hh n hd hu).symm))
  refine ⟨fderiv ℝ W v,?_,?_⟩
  · have he : Q f u ∘ W = fun r => liftPhase (p.1,r) := by
      funext r
      rw [Function.comp_apply,Q,f.equation_eq hu hd]
      unfold W
      rw [track_eq,map_zero,sub_zero]
    have h := ((Q_smooth f u).differentiable (by norm_num) (W v)).hasFDerivAt.comp v
      hw.hasFDerivAt
    rw [he] at h
    have hh := liftPhase.hasFDerivAt.comp v (hasFDerivAt_prodMk_right (𝕜:=ℝ) p.1 v)
    intro dv
    exact congrArg (fun A : Plane →L[ℝ] Path => A dv) (h.unique hh)
  have he := OpticalPath.endpoint.hasFDerivAt.comp v hw.hasFDerivAt
  rw [← he.fderiv]
  exact shoot_regular (Flow.valid hd hp)

def output (u : Model) (q : Plane × Path) := density f s u q.1 q.2

theorem output_smooth (u : Model) : ContDiff ℝ 3 (output f s u) :=
  by
    have hd : ContDiff ℝ 3 (fun q : Plane × Path => (u,q)) := contDiff_const.prodMk contDiff_id
    have hv := (density_smooth f s).comp hd
    exact hv

theorem L_apply (u : Model) (v : Plane) (w : Path) (m : C(I,ℝ)) (h : Body) :
    L f s (u,v,w,m) h =
      (OpticalPath.endpoint h.2.1,
       fderiv ℝ (Q f u) w h.2.1 - J h.1,
       h.2.2 - fderiv ℝ (output f s u) (v,w) (h.1,h.2.1)) := by
  let V := ContinuousLinearMap.fst ℝ Plane (Path × C(I,ℝ))
  let Z := ContinuousLinearMap.snd ℝ Plane (Path × C(I,ℝ))
  let W := (ContinuousLinearMap.fst ℝ Path C(I,ℝ)).comp Z
  let M := (ContinuousLinearMap.snd ℝ Path C(I,ℝ)).comp Z
  let q : Body := (v,w,m)
  have he : (fun r : Body => block f s (u,r)) = fun r : Body =>
      (OpticalPath.endpoint (W r),Q f u (W r) - J (V r),M r - output f s u (V r,W r)) := by
    funext r
    rcases r with ⟨a,y,c⟩
    rw [block_eq,Q_sub] <;> rfl
  have hd : HasFDerivAt (fun r : Body => block f s (u,r)) (L f s (u,q)) q :=
    ((block_smooth f s).differentiable (by norm_num) _).hasFDerivAt.comp q
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) u q)
  have hq := ((Q_smooth f u).differentiable (by norm_num) w).hasFDerivAt.comp q
    W.hasFDerivAt
  have ho := ((output_smooth f s u).differentiable (by norm_num) (v,w)).hasFDerivAt.comp q
    (V.hasFDerivAt.prodMk W.hasFDerivAt)
  have ha := (OpticalPath.endpoint.hasFDerivAt.comp q W.hasFDerivAt).prodMk
    ((hq.sub (J.hasFDerivAt.comp q V.hasFDerivAt)).prodMk (M.hasFDerivAt.sub ho))
  rw [he] at hd
  exact congrArg (fun A : Body →L[ℝ] Body => A h) (hd.unique ha)

def correction (A : Path →L[ℝ] Path) (H : Plane →L[ℝ] Path)
    (B : Plane →L[ℝ] Plane) (C : Plane × Path →L[ℝ] C(I,ℝ)) : Body →L[ℝ] Body :=
  let V := ContinuousLinearMap.fst ℝ Plane (Path × C(I,ℝ))
  let Z := ContinuousLinearMap.snd ℝ Plane (Path × C(I,ℝ))
  let W := (ContinuousLinearMap.fst ℝ Path C(I,ℝ)).comp Z
  let M := (ContinuousLinearMap.snd ℝ Path C(I,ℝ)).comp Z
  let D := A.comp W
  let P := B.comp (V - OpticalPath.endpoint.comp D)
  let F := D + H.comp P
  P.prod (F.prod (M + C.comp (P.prod F)))

theorem inverse_left (hu : f.agrees u n) (hd : SimpleDisc n R) (hp : p ∈ Flow.openPairs R) :
    ∃ G : Body →L[ℝ] Body, ∀ h, G (L f s (u,state f s u hd p) h) = h := by
  let w := joined hd p
  let v := vel n p
  let C := fderiv ℝ (output f s u) (v,w)
  obtain ⟨H,hH,hB⟩ := tangent f hu hd hp
  obtain ⟨A,hA⟩ := Q_regular f hu hd w
  let B := (LinearEquiv.ofBijective (OpticalPath.endpoint ∘L H).toLinearMap hB).toContinuousLinearEquiv
  refine ⟨correction A.symm.toContinuousLinearMap H B.symm.toContinuousLinearMap C,?_⟩
  rintro ⟨a,y,m⟩
  rw [state,L_apply]
  have ha : A.symm (fderiv ℝ (Q f u) w y - J a) = y - H a := by
    rw [← hH a,← map_sub,← hA]
    exact A.symm_apply_apply _
  have hb : B.symm (OpticalPath.endpoint y - OpticalPath.endpoint (y-H a)) = a := by
    rw [map_sub OpticalPath.endpoint,sub_sub_cancel]
    exact B.symm_apply_apply a
  let D := A.symm (fderiv ℝ (Q f u) w y - J a)
  let P := B.symm (OpticalPath.endpoint y - OpticalPath.endpoint D)
  have hp' : P = a := by unfold P D; rw [ha,hb]
  change (P,D + H P,m - C (a,y) + C (P,D+H P)) = (a,y,m)
  rw [hp',show D = y-H a from ha,sub_add_cancel,sub_add_cancel]

#print axioms inverse_left
end Helmholtz.Simple.Upper.HalfOrder.Variation.PencilLine
end
