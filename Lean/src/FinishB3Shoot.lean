import FinishB3Trajectory

/-! A first-order inversion over the compact closure. Only the
ordinary nonfocality of a single disk is used to prove membership
in the group of units. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Interfaces.RayForms.OpticalPath
open Helmholtz.P1S5Prior (Param media compact_family)
open Helmholtz.P1S5Polar (Joint)
open Incoming.Boundary Incoming.Boundary.Flow
open Set Filter Metric
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {R r : ℝ} {hs : SimpleFamily S}
  {a : Param S} {p : Joint}

def shoots (hs : SimpleFamily S) (a : Param S) (p : Joint) :=
  (p.1,expMap hs a p)

def initial (n : Medium) (p : Joint) := (p.1,velocity n p.1 p.2)

abbrev Jacobian := Joint →L[ℝ] Joint

def matrix (hs : SimpleFamily S) (p : Param S × Joint) : Jacobian :=
  (ContinuousLinearMap.fst ℝ Plane Plane).prod
    (OpticalPath.endpoint.comp (propagate (lin hs p)))

theorem shoots_derivative (hs : SimpleFamily S) (hne : S.Nonempty) (a : Param S) (p : Joint) :
    HasFDerivAt (shoots hs a) (matrix hs (a,p)) p :=
  (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt.prodMk
    (OpticalPath.endpoint.hasFDerivAt.comp p (path_deriv hs hne a p))

theorem matrix_continuous (hs : SimpleFamily S) (hne : S.Nonempty) :
    Continuous (matrix hs) := by
  have h₁ : Continuous (fun p => OpticalPath.endpoint.comp (propagate (lin hs p))) :=
    continuous_const.clm_comp ((inverse_joint hs hne).clm_comp continuous_const)
  refine continuous_clm_apply.mpr ?_
  intro u
  exact continuous_const.prodMk (h₁.clm_apply (continuous_const (y:=u)))

theorem initial_derivative (hne : S.Nonempty) (hd : SimpleDisc (media hs a) R)
    (hp : p ∈ openPairs R) :
    DifferentiableAt ℝ (initial (media hs a)) p :=
  differentiableAt_fst.prodMk
    ((velocity_three hs hne a hd hp).differentiableAt (by norm_num))

theorem differential_inverse (hne : S.Nonempty) (hd : SimpleDisc (media hs a) R)
    (hp : p ∈ openPairs R) :
    let D := matrix hs (a,initial (media hs a) p)
    IsUnit D ∧ HasFDerivAt (initial (media hs a)) (Ring.inverse D) p := by
  let f := initial (media hs a)
  let D := matrix hs (a,f p)
  let H := fderiv ℝ f p
  have hg : HasFDerivAt (shoots hs a) D (f p) := shoots_derivative hs hne a _
  have hf : HasFDerivAt f H p := (initial_derivative hne hd hp).hasFDerivAt
  have hh : id =ᶠ[𝓝 p] shoots hs a ∘ f := by
    filter_upwards [(open_pairs R).mem_nhds hp] with q hq
    exact Prod.ext rfl (evaluated hs a (valid hd hq)).symm
  have he : D * H = 1 :=
    ((hg.comp p hf).congr_of_eventuallyEq hh).unique (hasFDerivAt_id _)
  have hsur : Function.Surjective D := fun z => ⟨H z,congrArg (fun A : Jacobian => A z) he⟩
  have hin : Function.Injective D.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsur
  have he' : H*D = 1 := by
    apply ContinuousLinearMap.ext
    intro z
    apply (show Function.Injective D from hin)
    change (D*H) (D z) = D z
    rw [he] <;> rfl
  have unit : IsUnit D := ⟨⟨D,H,he,he'⟩,rfl⟩
  have hD : Ring.inverse D = H := by
    calc
      Ring.inverse D = Ring.inverse D * (D*H) := by rw [he,mul_one]
      _ = H := by rw [← mul_assoc,Ring.inverse_mul_cancel _ unit,one_mul]
  exact ⟨unit,hD.symm ▸ hf⟩

def VelocityContinuous (hs : SimpleFamily S) (R : ℝ) :=
  ContinuousOn (fun p : Param S × Joint =>
    velocity (media hs p.1) p.2.1 p.2.2) (univ ×ˢ openPairs R)

theorem openPairs_eq (r : ℝ) : openPairs r = ball (0:Joint) r := by
  ext z
  simp only [openPairs,mem_prod,mem_ball_zero_iff,Prod.norm_def,max_lt_iff]

def sampling (hs : SimpleFamily S) (p : Param S × Joint) := (p.1,initial (media hs p.1) p.2)

theorem VelocityContinuous.on_closed (h : VelocityContinuous hs R) (hr : r < R) :
    ContinuousOn (sampling hs) (univ ×ˢ closedBall 0 r) := by
  rw [VelocityContinuous,openPairs_eq] at h
  exact continuousOn_fst.prodMk (continuous_snd.fst.continuousOn.prodMk
    (h.mono fun _ hp => ⟨hp.1,closedBall_subset_ball hr hp.2⟩))

private theorem uniform_values {A : Type} [TopologicalSpace A] [CompactSpace A]
    (g : A × Joint → Joint) (hg : ContinuousOn g (univ ×ˢ closedBall 0 r)) :
    ∃ V : ℝ, 0 < V ∧ ∀ a : A, MapsTo (fun x => g (a,x)) (ball 0 r) (ball 0 V) := by
  obtain ⟨V,hV,hv⟩ := fixed_compact (g:=g)
    (isCompact_univ.prod (isCompact_closedBall (0:Joint) r)) hg
  exact ⟨V,hV,fun a p hp => hv (x:=(a,p)) ⟨mem_univ _,ball_subset_closedBall hp⟩⟩

theorem VelocityContinuous.values (h : VelocityContinuous hs R) (hr : r < R) :
    ∃ V : ℝ, 0 < V ∧ ∀ a, MapsTo (initial (media hs a)) (ball 0 r) (ball 0 V) := by
  letI : CompactSpace (Param S) := isCompact_iff_compactSpace.mp (compact_family hs)
  exact uniform_values (r:=r) (A:=Param S) (fun p => (sampling hs p).2) (h.on_closed hr).snd

end Helmholtz.Simple.Upper.Uniform
end
