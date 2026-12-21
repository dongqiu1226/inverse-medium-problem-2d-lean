import GeRigidTransfer

/-!
Lemma 5.3, lines 1572–1581. Classification C.
Subtract the two incoming primitives and the endpoint product before
differentiation. The mixed derivatives cancel on the open lap.
No integrability assertion at grazing is needed for the individual
mixed derivatives.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

def RayData (b : ℝ) (n : Index) (U : Traces) (X : Family) :=
  CollarMedium b n ∧ Away b n ∧ Lens b n U X

def balance (b : ℝ) (n m : Index) (U V : Traces) (s u : ℝ) :=
  let w := difference b n m
  lifted b n U w s u - lifted b m V w s u -
    w s (s+u)*(incidence b n s u-incidence b m s u)

def mixed (w : Traces) (s t : ℝ) := entryRate w s t * entryRate w t s

variable {b s u : ℝ} {n m : Index} {U V w : Traces} {X Y : Family}

theorem RayData.gap (h : RayData b n U X) (g : RayData b m V Y) (hb : 1 < b) :
    ContDiff ℝ 2 (Function.uncurry (difference b n m)) :=
  difference_regular hb h.1 g.1 h.2.1 g.2.1

theorem RayData.slice (h : RayData b n U X) (g : RayData b m V Y)
    (hb : 1 < b) (s : ℝ) : Continuous (difference b n m s) :=
  PhaseLift.joint_left (h.gap g hb).continuous s

theorem balance_cont (h : RayData b n U X) (g : RayData b m V Y)
    (hb : 1 < b) (s : ℝ) :
    ContinuousOn (balance b n m U V s) (Icc 0 (circulation b)) := by
  have hw := h.slice g hb s
  exact ((h.2.2.lifted_cont hb h.1 h.2.1 hw).sub
    (g.2.2.lifted_cont hb g.1 g.2.1 hw)).sub
      ((hw.comp (continuous_const.add continuous_id)).continuousOn.mul
        ((incidence_continuous hb h.1 h.2.1 s).sub
          (incidence_continuous hb g.1 g.2.1 s)))

theorem balance_derivative (h : RayData b n U X) (g : RayData b m V Y)
    (hb : 1 < b) (s : ℝ) (hu : u ∈ Ioo (0:ℝ) (circulation b)) :
    HasDerivAt (balance b n m U V s) (mixed (difference b n m) s (s+u)) u := by
  let w := difference b n m
  have hw : Continuous (w s) := h.slice g hb s
  have hd : DifferentiableAt ℝ (Function.uncurry w) (s,s+u) :=
    (h.gap g hb).differentiable (by norm_num) _
  have ht : HasDerivAt (fun v ↦ w s (s+v)) (entryRate w (s+u) s) u := by
    have he := (rate_last hd).comp u ((hasDerivAt_id' u).const_add s)
    simpa only [mul_one,Function.comp_def,w,exit_entry] using he
  have hh := (h.2.2.lifted_deriv hb h.1 h.2.1 hw hu).sub
    (g.2.2.lifted_deriv hb g.1 g.2.1 hw hu)
  have hi := (incidence_diff (zero_lt_one.trans hb) h.2.1 hu s).hasDerivAt.sub
    (incidence_diff (zero_lt_one.trans hb) g.2.1 hu s).hasDerivAt
  refine (hh.sub (ht.mul hi)).congr_deriv ?_
  simp only [mixed,Pi.sub_apply,incidence_difference hb h.2.1 g.2.1 s hu,w]
  ring

#print axioms RayData.gap
#print axioms RayData.slice
#print axioms balance_cont
#print axioms balance_derivative
end Helmholtz.Simple.Rigidity
end
