import P1S5Homothety

/-!
Class C. Lemma 5.9, source/main.tex 3221–3226.
On one parameter slice of the canonical system the velocity and its
derivative extend continuously to both endpoints. The dual Euler
equation therefore extends from the open segment to the closed one.
-/
noncomputable section
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation Set Metric Filter MeasureTheory
open Helmholtz.P1S5Flow
open scoped Topology NNReal ENNReal ContDiff
set_option maxHeartbeats 1400000

open Helmholtz.Concentration.BTwo.Ge
variable {B R e δ β : ℝ} {l : ℕ} {n : Medium} {u : Helmholtz.Data.Medium}
  {z w : Plane}

variable {x p : Trajectory} {g : Multiplier} {M : MetricFamily} {t : ℝ}

theorem zero_window : (0:ℝ) ∈ Window := by constructor <;> norm_num

theorem slice_regular (hr : RayC 2 x) (ht : t ∈ seg) : NearC 2 (fun s => x s 0) t := by
  have hp : ContDiff ℝ (2:ℕ) (fun u : ℝ => (u,(0:ℝ))) := contDiff_id.prodMk contDiff_const
  exact (hr t ht 0 zero_window).comp (f := fun u => (u,0)) (NearC.of_contDiff hp t)

theorem slice_continuous (hr : RayC 2 x) : ContinuousOn (fun s => x s 0) seg :=
  fun _ ht => (slice_regular hr ht).at_point.continuousAt.continuousWithinAt

theorem slice_derivative (hr : RayC 2 x) : ContinuousOn (deriv (fun s => x s 0)) seg := by
  intro t ht
  exact ((slice_regular hr ht).axis_at 1 (by decide : 1+1 ≤ 2)).at_point.continuousAt.continuousWithinAt

theorem extend_identity {E : Type*} [TopologicalSpace E] [T2Space E] {f h : ℝ → E}
    (hf : ContinuousOn f seg) (hh : ContinuousOn h seg) (he : EqOn f h interiorTime) :
    EqOn f h seg := by
  apply he.of_subset_closure hf hh Ioo_subset_Icc_self
  rw [interiorTime,closure_Ioo (zero_ne_one' ℝ)]

theorem slice_position (hr : RayFamily 2 M z w x p g) (ht : t ∈ seg) :
    HasDerivAt (fun s => x s 0) (velocityRay p g t 0) t := by
  have hv := hr.2.1.velocity hr.2.2.1
  have he : EqOn (deriv (fun s => x s 0)) (fun s => velocityRay p g s 0) seg := by
    apply extend_identity (slice_derivative hr.1) (slice_continuous hv)
    intro s hs
    have h : HasDerivAt (fun u => x u 0) (velocityRay p g s 0) s :=
      (hr.2.2.2.2.2 _ hs _ zero_window).1
    exact h.deriv
  rw [← show deriv (fun s => x s 0) t = velocityRay p g t 0 from he ht]
  exact ((slice_regular hr.1 ht).diff (by decide)).hasDerivAt

theorem dual_accel {u v a y : Plane} (hm : 0 < M y 0)
    (ha : ∀ i, a i = (M y 0)⁻¹ * numer v (metricGrad M y 0) i) :
    2 * M y 0 * inner ℝ a u = fderiv ℝ (familyAt M 0) y u * ‖v‖^2 -
      2*fderiv ℝ (familyAt M 0) y v * inner ℝ v u := by
  rw [spatial_pair,spatial_pair,PiLp.inner_apply,PiLp.inner_apply,
    Fin.sum_univ_two,Fin.sum_univ_two,ha,ha]
  simp only [RCLike.inner_apply,conj_trivial,numer,velocity_sq,pairGrad]
  field_simp
  ring

theorem slice_interior (hr : RayFamily 2 M z w x p g) (hc : WindowC 3 M)
    (hm : 0 < M (x t 0) 0) (ht : t ∈ interiorTime) :
    opticalLaw (familyAt M 0) (x t 0) (velocityRay p g t 0)
      (deriv (fun s => velocityRay p g s 0) t) := by
  intro u
  apply dual_accel hm
  intro i
  have hv := slice_regular (hr.2.1.velocity hr.2.2.1) (inside ht)
  exact (scalar_component (hv.diff (by decide)).hasDerivAt i).unique
    (canonical_acceleration (J:=0) hr hc ht zero_window hm i)

theorem slice_law (hr : RayFamily 2 M z w x p g) (hc : WindowC 3 M)
    (hm : ∀ y, 0 < M y 0) (hd : ContDiff ℝ 2 (familyAt M 0)) (ht : t ∈ seg) :
    opticalLaw (familyAt M 0) (x t 0) (velocityRay p g t 0)
      (deriv (fun s => velocityRay p g s 0) t) := by
  intro u
  let X := fun s => x s 0
  let V := fun s => velocityRay p g s 0
  let F := familyAt M 0
  have hx : ContinuousOn X seg := slice_continuous hr.1
  have hv : ContinuousOn V seg := slice_continuous (hr.2.1.velocity hr.2.2.1)
  have ha : ContinuousOn (deriv V) seg := slice_derivative (hr.2.1.velocity hr.2.2.1)
  have hf : Continuous F := hd.continuous
  have hg : Continuous (fderiv ℝ F) := hd.continuous_fderiv (by norm_num)
  have he : EqOn (fun s => 2 * F (X s) * inner ℝ (deriv V s) u)
      (fun s => fderiv ℝ F (X s) u * ‖V s‖^2 -
        2 * fderiv ℝ F (X s) (V s) * inner ℝ (V s) u) seg := by
    apply extend_identity
    · fun_prop
    · fun_prop
    intro s hs
    exact slice_interior hr hc (hm _) hs u
  exact he ht

theorem slice_speed (hr : RayFamily 2 M z w x p g) (hz : z ∈ BTwo.K) (hw : w ∈ BTwo.K)
    (hm : ∀ y, 0 < M y 0) (ht : t ∈ seg) :
    Real.sqrt (M (x t 0) 0) * ‖velocityRay p g t 0‖ = travel M z w 0 := by
  have hp : 0 ≤ travel M z w 0 := by
    apply le_csInf
    · exact ⟨_,(BTwo.chord_path hz hw).member _⟩
    rintro L ⟨γ,_,_,_,_,rfl⟩
    exact intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ =>
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have h := energy_identity (J:=0) hr ht zero_window
  rw [velocity_sq,← Real.sq_sqrt (hm (x t 0)).le,← mul_pow] at h
  exact (sq_eq_sq₀ (by positivity) hp).mp h

#print axioms zero_window
#print axioms slice_regular
#print axioms slice_continuous
#print axioms slice_derivative
#print axioms extend_identity
#print axioms slice_position
#print axioms dual_accel
#print axioms slice_interior
#print axioms slice_law
#print axioms slice_speed
end Helmholtz.Concentration.P1S5Geometry
end
