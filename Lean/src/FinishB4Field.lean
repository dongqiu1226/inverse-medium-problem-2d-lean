import FinishB4Space

/-! Joint C⁰ dependence of the optical field and of its phase derivative
in the C² coefficient topology. Reuse the two-jet factorization of
WFB2FieldJoint, without presupposing a simple compact family. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Smoothing.Disk
open Helmholtz.Data Helmholtz.Interfaces.RayForms Helmholtz.Convexity
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 512

variable {c : ℝ}

theorem load_cont (c : ℝ) :
    Continuous (fun p : Base c × (Plane × Plane) => loadJet (read p.1) p.2) ∧
    Continuous (fun p : Base c × (Plane × Plane) => fderiv ℝ (loadJet (read p.1)) p.2) := by
  have hp : Continuous (fun p : Base c × (Plane × Plane) => (p.1,p.2.1)) := by fun_prop
  have h₀ := (value_cont c).comp hp
  have h₁ := (first_cont c).comp hp
  have h₂ := (second_cont c).comp hp
  refine ⟨h₀.prodMk (h₁.prodMk continuous_snd.snd),continuous_clm_apply.mpr ?_⟩
  intro v
  have hc := (h₁.clm_apply (continuous_const (y:=v.1))).prodMk
    ((h₂.clm_apply (continuous_const (y:=v.1))).prodMk (continuous_const (y:=v.2)))
  convert! hc using 1
  funext p
  have hn := (info p.1).1
  have hd := hn.fderiv_right (m:=1) (by norm_num)
  have hx := (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt (x:=p.2)
  have hv := (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt (x:=p.2)
  have h := (((hn.differentiable (by norm_num)) p.2.1).hasFDerivAt.comp p.2 hx).prodMk
    ((((hd.differentiable (by norm_num)) p.2.1).hasFDerivAt.comp p.2 hx).prodMk hv)
  exact congrArg (fun L : (Plane × Plane) →L[ℝ] PhaseJet => L v) h.fderiv

theorem field_d_cont (c : ℝ) :
    Continuous (fun p : Base c × (Plane × Plane) =>
      fderiv ℝ (geodesicField (read p.1)) p.2) := by
  obtain ⟨hc,hd⟩ := load_cont c
  have hj : Continuous (fun p : Base c × (Plane × Plane) =>
      fderiv ℝ jetField (loadJet (read p.1) p.2)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hp : 0 < (loadJet (read p.1) p.2).1 := (read p.1).pos _
    have hc' : ContinuousAt (fun z : Base c × (Plane × Plane) => loadJet (read z.1) z.2) p := hc.continuousAt
    have hcomp := ((jet_field_regular hp).continuousAt_fderiv one_ne_zero).comp (f := fun z : Base c × (Plane × Plane) => loadJet (read z.1) z.2) hc'
    exact hcomp
  convert! hj.clm_comp hd using 1
  funext p
  have hn := (info p.1).1
  have h₁ : Differentiable ℝ (loadJet (read p.1)) :=
    ((hn.differentiable (by norm_num)).comp differentiable_fst).prodMk
      ((((hn.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num)).comp
        differentiable_fst).prodMk differentiable_snd)
  have hp : 0 < (loadJet (read p.1) p.2).1 := (read p.1).pos _
  exact fderiv_comp p.2 ((jet_field_regular hp).differentiableAt one_ne_zero) (h₁ p.2)

theorem field_cont (c : ℝ) :
    Continuous (fun p : Base c × PhaseState => geodesicField (read p.1) p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have h : 0 < (loadJet (read p.1) p.2).1 := (read p.1).pos _
  exact (jet_field_regular h).continuousAt.comp
    (f:=fun q : Base c × PhaseState => loadJet (read q.1) q.2) (load_cont c).1.continuousAt

theorem uniform_field {u : ℕ → Base c} {a : Base c} (ht : Tendsto u atTop (𝓝 a)) (R : ℝ) :
    TendstoUniformlyOn (fun i => geodesicField (read (u i)))
      (geodesicField (read a)) atTop (closedBall 0 R) := by
  let F : C(Base c × PhaseState, PhaseState) := ⟨_,field_cont c⟩
  have h := F.curry.continuous.continuousAt.tendsto.comp ht
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h _
    (isCompact_closedBall _ _)

theorem energy_cont (c : ℝ) :
    Continuous (fun p : Base c × PhaseState => unitEnergy (read p.1) p.2) :=
  ((value_cont c).comp (continuous_fst.prodMk continuous_snd.fst)).mul (continuous_snd.snd.norm.pow 2)

end Helmholtz.Simple.Diff.Smoothing.Disk
end
