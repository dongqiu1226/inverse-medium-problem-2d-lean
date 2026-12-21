import Helmholtz.P1S5Closure

/-!
Class C. Lemma 5.5, source/main.tex 1629–1642, 1665–1672.
The geodesic vector field is jointly continuous in the closed prior
and the initial phase point. On each bounded phase ball the limiting
field is Lipschitz. The constant may depend on that limit.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Prior Helmholtz.Convexity
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000
variable {S : Set Medium} {n : Medium} {b R t : ℝ}

def geodesicField (n : Medium) (z : Plane × Plane) :=
  (z.2,-accelerationTerm n z.1 z.2)

theorem first_eval (hs : SimpleFamily S) :
    Continuous (fun p : Param S × Plane => fderiv ℝ (media hs p.1).n p.2) := by
  have he : Continuous (fun p : Param S × Plane => p.1.val p.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have h := (continuousMultilinearCurryFin1 ℝ Plane ℝ).continuous.comp
    ((continuous_apply (1 : Fin 5)).comp he)
  convert! h using 1
  funext p
  change fderiv ℝ (media hs p.1).n p.2 =
    continuousMultilinearCurryFin1 ℝ Plane ℝ (p.1.val p.2 1)
  rw [← (media_spec hs p.1).2.2.2]
  ext y
  change _ = iteratedFDeriv ℝ 1 (media hs p.1).n p.2 (fun _ => y)
  rw [iteratedFDeriv_one_apply]

theorem field_joint (hs : SimpleFamily S) :
    Continuous (fun p : Param S × (Plane × Plane) => geodesicField (media hs p.1) p.2) := by
  have hp : Continuous (fun p : Param S × (Plane × Plane) => (p.1,p.2.1)) := by fun_prop
  have h₀ : Continuous (fun p : Param S × (Plane × Plane) => (media hs p.1).n p.2.1) :=
    (evaluation hs).comp hp
  have h₁ : Continuous (fun p : Param S × (Plane × Plane) => fderiv ℝ (media hs p.1).n p.2.1) :=
    (first_eval hs).comp hp
  have h₂ : Continuous (fun p : Param S × (Plane × Plane) => gradient (media hs p.1).n p.2.1) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp h₁
  have hv : Continuous (fun p : Param S × (Plane × Plane) => p.2.2) := by fun_prop
  exact hv.prodMk ((((h₁.clm_apply hv).div h₀ (fun p => ((media hs p.1).pos p.2.1).ne')).smul hv).sub
    (((hv.norm.pow 2).div (continuous_const.mul h₀)
      (fun p => mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) ((media hs p.1).pos p.2.1).ne')).smul h₂)).neg

theorem field_c1 (hn : ContDiff ℝ 2 n.n) : ContDiff ℝ 1 (geodesicField n) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ n.n) := hn.fderiv_right (by norm_num)
  have hg : ContDiff ℝ 1 (gradient n.n) :=
    (InnerProductSpace.toDual ℝ Plane).symm.contDiff.comp hd
  have h₀ : ContDiff ℝ 1 n.n := hn.of_le (by norm_num)
  have hx : ContDiff ℝ 1 (fun z : Plane × Plane => z.1) := contDiff_fst
  have hv : ContDiff ℝ 1 (fun z : Plane × Plane => z.2) := contDiff_snd
  have h₁ := (((hd.comp hx).clm_apply hv).div (h₀.comp hx) (fun z => (n.pos z.1).ne')).smul hv
  have h₂ := ((hv.norm_sq ℝ).div ((contDiff_const (c:=(2:ℝ))).mul (h₀.comp hx))
    (fun z => mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (n.pos z.1).ne')).smul (hg.comp hx)
  exact hv.prodMk (h₁.sub h₂).neg

theorem field_uniform (hs : SimpleFamily S) {a : Param S} {A : ℕ → Param S}
    (ha : Tendsto A atTop (𝓝 a)) (R : ℝ) :
    TendstoUniformlyOn (fun i => geodesicField (media hs (A i)))
      (geodesicField (media hs a)) atTop (closedBall 0 R) := by
  let F : C(Param S × (Plane × Plane), Plane × Plane) := ⟨_,field_joint hs⟩
  have h := F.curry.continuous.continuousAt.tendsto.comp ha
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h _
    (isCompact_closedBall _ _)

#print axioms first_eval
#print axioms field_joint
#print axioms field_c1
#print axioms field_uniform
end Helmholtz.Interfaces.RayForms
end
