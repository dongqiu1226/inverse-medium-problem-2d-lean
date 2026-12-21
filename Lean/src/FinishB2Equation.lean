import FinishB2Probe

/-! The derivative of the boundary-value equation with respect to
the coefficient factors through the values and first spatial
derivatives of that coefficient on one trajectory. Weight and
position are recorded in the same system. -/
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
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 1536
attribute [local instance] modelGroup modelSpace
set_option backward.isDefEq.respectTransparency false

open Helmholtz.WFB1.Paths (compose_regular)
open Helmholtz.WFB2.Paths (integrate)
open scoped RealInnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def zip : C(I,E) × C(I,F) →L[ℝ] C(I,E × F) := by
  let L : C(I,E) × C(I,F) →ₗ[ℝ] C(I,E × F) :=
    { toFun := fun p => ⟨fun t => (p.1 t,p.2 t),p.1.continuous.prodMk p.2.continuous⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply L.mkContinuous 1
  intro p
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  change ‖(p.1 t,p.2 t)‖ ≤ ‖p‖
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le_max (p.1.norm_coe_le_norm _) (p.2.norm_coe_le_norm _)

variable (f : Floor) (s : Survey)

theorem lift_smooth : ContDiff ℝ 4 f.liftVal := by
  exact ((contDiff_id.pow 2).add f.cap.contDiff).sqrt (fun x => (f.square_pos x).ne')

def grad (r : Reading) := (fderiv ℝ f.liftVal r.1).comp r.2

theorem grad_smooth : ContDiff ℝ 3 (grad f) :=
  (((lift_smooth f).fderiv_right (by norm_num : (3:ℕ∞ω)+1 ≤ 4)).comp
    contDiff_fst).clm_comp contDiff_snd

def vectorAt (p : Reading × PhaseState) : PhaseState :=
  let v := p.2.2
  let m := f.liftVal p.1.1
  let q := grad f p.1
  (v,-((q v / m) • v - (‖v‖^2 / (2*m)) • (InnerProductSpace.toDual ℝ Plane).symm q))

theorem vectorAt_smooth : ContDiff ℝ 3 (vectorAt f) := by
  have hv : ContDiff ℝ 3 (fun z : Reading × PhaseState => z.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hu : ContDiff ℝ 3 (fun z : Reading × PhaseState => f.liftVal z.1.1) :=
    ((lift_smooth f).of_le (by norm_num : (3:ℕ∞ω) ≤ 4)).comp
      (contDiff_fst.comp contDiff_fst)
  have hd : ContDiff ℝ 3 (fun z : Reading × PhaseState => grad f z.1) :=
    (grad_smooth f).comp contDiff_fst
  have hg := (InnerProductSpace.toDual ℝ Plane).symm.contDiff.comp hd
  exact hv.prodMk ((((hd.clm_apply hv).div hu (fun z => (f.lift_pos _).ne')).smul hv).sub
    (((hv.norm_sq ℝ).div (contDiff_const.mul hu)
      (fun z => mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (f.lift_pos _).ne')).smul hg)).neg

theorem vectorAt_eq (u : Model) (p : PhaseState) :
    vectorAt f (atState (u,p),p) = f.field (u,p) := by
  have he : fderiv ℝ (f.value u) p.1 = grad f (atState (u,p)) :=
    (((lift_smooth f).differentiable (by norm_num) _).hasFDerivAt.comp _
      (((readout_spec u).1.differentiable (by norm_num) p.1).hasFDerivAt)).fderiv
  unfold Floor.field Floor.force
  simp only [gradient,he] <;> rfl

def weightAt (p : Plane × Reading) : ℝ := speed s p.1 / f.liftVal p.2.1

theorem weightAt_smooth : ContDiff ℝ 3 (weightAt f s) :=
  ((speed_smooth s).comp contDiff_fst).div
    (((lift_smooth f).of_le (by norm_num : (3:ℕ∞ω) ≤ 4)).comp
      (contDiff_fst.comp contDiff_snd)) (fun _ => (f.lift_pos _).ne')

def dynamics : C(Reading × PhaseState,PhaseState) :=
  ⟨vectorAt f,(vectorAt_smooth f).continuous⟩

def observable : C(Plane × Reading,ℝ) :=
  ⟨weightAt f s,(weightAt_smooth f s).continuous⟩

def mass (z : Stream × Plane) : C(I,ℝ) :=
  (observable f s).comp (Pencil.join (z.2,z.1))

theorem mass_smooth : ContDiff ℝ 3 (mass f s) := by
  have h : ContDiff ℝ 3 ((observable f s).comp : C(I,Plane × Reading) → C(I,ℝ)) := by
    simpa using! compose_regular 3 (observable f s) (by simpa using! weightAt_smooth f s)
  have hj : ContDiff ℝ 3 (Pencil.join : Plane × Stream → C(I,Plane × Reading)) :=
    ContinuousLinearMap.contDiff _
  exact h.comp (hj.comp (contDiff_snd.prodMk contDiff_fst))

def residual (z : Stream × Body) : Body :=
  (OpticalPath.endpoint z.2.2.1,
   z.2.2.1 - integrate ((dynamics f).comp (zip (z.1,z.2.2.1))) - liftPhase (0,z.2.1),
   z.2.2.2 - mass f s (z.1,z.2.1))

theorem residual_smooth : ContDiff ℝ 3 (residual f s) := by
  have h : ContDiff ℝ 3 ((dynamics f).comp : C(I,Reading × PhaseState) → Path) := by
    simpa using! compose_regular 3 (dynamics f) (by simpa using! vectorAt_smooth f)
  have hj : ContDiff ℝ 3 (zip : Stream × Path → C(I,Reading × PhaseState)) :=
    ContinuousLinearMap.contDiff _
  have hv : ContDiff ℝ 3 (fun z : Stream × Body => z.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hw : ContDiff ℝ 3 (fun z : Stream × Body => z.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have ht : ContDiff ℝ 3 (fun z : Stream × Body => z.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  exact (OpticalPath.endpoint.contDiff.comp hw).prodMk
    (((hw.sub ((integrate : Path →L[ℝ] Path).contDiff.comp (h.comp
        (hj.comp (contDiff_fst.prodMk hw))))).sub
      (liftPhase.contDiff.comp (contDiff_const.prodMk hv))).prodMk
      (ht.sub ((mass_smooth f s).comp (contDiff_fst.prodMk hv))))

def pack (z : Node) := (probe z,z.2)

theorem pack_smooth : ContDiff ℝ 3 pack := probe_smooth.prodMk contDiff_snd

def block (z : Node) := residual f s (pack z)

theorem block_smooth : ContDiff ℝ 3 (block f s) := (residual_smooth f s).comp pack_smooth

def density (u : Model) (v : Plane) (w : Path) :=
  mass f s (fixed u (v,w,0),v)

theorem density_smooth :
    ContDiff ℝ 3 (fun z : Model × Plane × Path => density f s z.1 z.2.1 z.2.2) :=
  (mass_smooth f s).comp ((probe_smooth.comp (contDiff_fst.prodMk
    ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const)))).prodMk
        (contDiff_fst.comp contDiff_snd))

theorem block_eq (u : Model) (v : Plane) (w : Path) (m : C(I,ℝ)) :
    block f s (u,v,w,m) =
    (OpticalPath.endpoint w,f.equation ((u,0,v),w),m-density f s u v w) := by
  have he : (dynamics f).comp (zip (probe (u,v,w,m),w)) =
      f.vector.comp (Pencil.join (u,w)) := by
    ext1 t
    exact vectorAt_eq f u (w t)
  unfold block pack residual
  simp only [he] <;> rfl

def load (p : Joint) : Body := (p.2,liftPhase (p.1,0),0)

def state {n : Medium} {R : ℝ} (u : Model) (hd : SimpleDisc n R) (p : Joint) : Body :=
  (vel n p,joined hd p,density f s u (vel n p) (joined hd p))

theorem state_eq {u : Model} {n : Medium} {R : ℝ} {p : Joint}
    (hu : f.agrees u n) (hd : SimpleDisc n R) (hp : p ∈ Flow.openPairs R) :
    block f s (u,state f s u hd p) = load p := by
  rw [state,block_eq,sub_self,f.equation_eq hu hd]
  have he : OpticalPath.endpoint (joined hd p) = p.2 := shoot_val (Flow.valid hd hp)
  rw [he,joined,track_eq]
  have hv : (p.1,vel n p) - ((0,vel n p) : PhaseState) = (p.1,0) := by
    simp
  rw [← map_sub,hv] <;> rfl

#print axioms block_smooth
#print axioms state_eq
end Helmholtz.Simple.Upper.HalfOrder.Variation.PencilLine
end
