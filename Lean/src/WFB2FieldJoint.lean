import P1S5OpticalField

/-! The phase derivative of the geodesic field is continuous jointly
in the compactified medium and the phase point. Only the second jet
of the limiting medium is needed here. -/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.P1S5Prior Helmholtz.Convexity Set
open scoped Topology ContDiff
set_option maxHeartbeats 1600000
variable {S : Set Medium}

theorem second_eval (hs : SimpleFamily S) :
    Continuous (fun p : Param S × Plane => fderiv ℝ (fderiv ℝ (media hs p.1).n) p.2) := by
  have he : Continuous (fun p : Param S × Plane => p.1.val p.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have h := (continuousMultilinearCurryFin1 ℝ Plane (Plane →L[ℝ] ℝ)).continuous.comp
    ((continuousMultilinearCurryRightEquiv' ℝ 1 Plane ℝ).continuous.comp
      ((continuous_apply (2 : Fin 5)).comp he))
  convert! h using 1
  funext p
  simp only [Function.comp_apply]
  rw [← (media_spec hs p.1).2.2.2]
  change _ = continuousMultilinearCurryFin1 ℝ Plane (Plane →L[ℝ] ℝ)
    (continuousMultilinearCurryRightEquiv' ℝ 1 Plane ℝ
      (iteratedFDeriv ℝ (1+1) (media hs p.1).n p.2))
  rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
  ext1 y
  change _ = iteratedFDeriv ℝ 1 (fderiv ℝ (media hs p.1).n) p.2 (fun _ => y)
  rw [iteratedFDeriv_one_apply]

abbrev PhaseJet := ℝ × (Plane →L[ℝ] ℝ) × Plane

def loadJet (n : Medium) (z : Plane × Plane) : PhaseJet :=
  (n.n z.1,fderiv ℝ n.n z.1,z.2)

def jetField (p : PhaseJet) : Plane × Plane :=
  (p.2.2,-((p.2.1 p.2.2 / p.1) • p.2.2 -
    (‖p.2.2‖^2 / (2*p.1)) • (InnerProductSpace.toDual ℝ Plane).symm p.2.1))

theorem jet_field_regular {p : PhaseJet} (hp : 0 < p.1) : ContDiffAt ℝ 1 jetField p := by
  have hx : ContDiffAt ℝ 1 (fun z : PhaseJet => z.1) p := contDiffAt_fst
  have hd : ContDiffAt ℝ 1 (fun z : PhaseJet => z.2.1) p := contDiffAt_fst.comp p contDiffAt_snd
  have hv : ContDiffAt ℝ 1 (fun z : PhaseJet => z.2.2) p := contDiffAt_snd.comp p contDiffAt_snd
  have hg := (InnerProductSpace.toDual ℝ Plane).symm.contDiff.contDiffAt.comp p hd
  have h₁ := ((hd.clm_apply hv).div hx hp.ne').smul hv
  have h₂ := ((hv.norm_sq ℝ).div ((contDiffAt_const (c:=(2:ℝ))).mul hx)
    (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hp.ne')).smul hg
  exact hv.prodMk (h₁.sub h₂).neg

theorem load_jet_joint (hs : SimpleFamily S) :
    Continuous (fun p : Param S × (Plane × Plane) => loadJet (media hs p.1) p.2) ∧
    Continuous (fun p : Param S × (Plane × Plane) => fderiv ℝ (loadJet (media hs p.1)) p.2) := by
  have hp : Continuous (fun p : Param S × (Plane × Plane) => (p.1,p.2.1)) := by fun_prop
  have h₀ := (evaluation hs).comp hp
  have h₁ := (first_eval hs).comp hp
  have h₂ := (second_eval hs).comp hp
  refine ⟨h₀.prodMk (h₁.prodMk continuous_snd.snd),continuous_clm_apply.mpr ?_⟩
  intro v
  have hc := (h₁.clm_apply (continuous_const (y:=v.1))).prodMk
    ((h₂.clm_apply (continuous_const (y:=v.1))).prodMk (continuous_const (y:=v.2)))
  convert! hc using 1
  funext p
  have hn := (media_spec hs p.1).2.2.1
  have hd := hn.fderiv_right (m:=1) (by norm_num)
  have hx := (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt (x:=p.2)
  have hv := (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt (x:=p.2)
  have h := (((hn.differentiable (by norm_num)) p.2.1).hasFDerivAt.comp p.2 hx).prodMk
    ((((hd.differentiable (by norm_num)) p.2.1).hasFDerivAt.comp p.2 hx).prodMk hv)
  exact congrArg (fun L : (Plane × Plane) →L[ℝ] PhaseJet => L v) h.fderiv

theorem field_derivative_joint (hs : SimpleFamily S) :
    Continuous (fun p : Param S × (Plane × Plane) =>
      fderiv ℝ (geodesicField (media hs p.1)) p.2) := by
  obtain ⟨hc,hd⟩ := load_jet_joint hs
  have hj : Continuous (fun p : Param S × (Plane × Plane) =>
      fderiv ℝ jetField (loadJet (media hs p.1) p.2)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hp : 0 < (loadJet (media hs p.1) p.2).1 := (media hs p.1).pos _
    have hc' : ContinuousAt (fun z : Param S × (Plane × Plane) => loadJet (media hs z.1) z.2) p := hc.continuousAt
    have hcomp := ((jet_field_regular hp).continuousAt_fderiv one_ne_zero).comp (f := fun z : Param S × (Plane × Plane) => loadJet (media hs z.1) z.2) hc'
    exact hcomp
  convert! hj.clm_comp hd using 1
  funext p
  have hn := (media_spec hs p.1).2.2.1
  have h₁ : Differentiable ℝ (loadJet (media hs p.1)) :=
    ((hn.differentiable (by norm_num)).comp differentiable_fst).prodMk
      ((((hn.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num)).comp
        differentiable_fst).prodMk differentiable_snd)
  have hp : 0 < (loadJet (media hs p.1) p.2).1 := (media hs p.1).pos _
  exact fderiv_comp p.2 ((jet_field_regular hp).differentiableAt one_ne_zero) (h₁ p.2)

#print axioms second_eval
#print axioms jet_field_regular
#print axioms load_jet_joint
#print axioms field_derivative_joint
end Helmholtz.Interfaces.RayForms
end
