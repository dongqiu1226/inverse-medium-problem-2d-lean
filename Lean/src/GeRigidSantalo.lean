import GeRigidOpticalMass

/-!
Lemma 5.3, lines 1573–1578. Classification B-interface and C.
Classical Santaló in incoming variables for a simple optical disk.
The input is a single medium and an arbitrary continuous test. It
contains no travel-time difference, derivative or rigidity estimate.
Source identification for the finite-regularity version remains open.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

open Helmholtz.Simple.PhaseLift (edgeMeasure)

abbrev pMeasure : Measure ℝ := volume.restrict (Ioc (-1:ℝ) 1)
abbrev entrance (b : ℝ) := (edgeMeasure (circulation b)).prod pMeasure

def SantaloFormula (b : ℝ) (n : Index) (X : Family) : Prop :=
  ∀ f : Index, ContinuousOn f (disk b) →
    Integrable (inflow n X f) (entrance b) ∧
      (∫ z, inflow n X f z ∂entrance b) =
        2*π*(∫ x in ball (0:Plane) b, n x*f x)

def opticalEnergy (b : ℝ) (n m : Index) :=
  ∫ x in ball (0:Plane) b, (Real.sqrt (n x)-Real.sqrt (m x))^2

variable {b : ℝ} {n m : Index} {X Y : Family}

theorem area_weight {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x*(1-Real.sqrt y/Real.sqrt x) + y*(1-Real.sqrt x/Real.sqrt y) =
      (Real.sqrt x-Real.sqrt y)^2 := by
  have he {a b : ℝ} (ha : 0 < a) :
      a*(1-b/Real.sqrt a) = a-Real.sqrt a*b := by
    have hp := Real.sqrt_pos.mpr ha
    field_simp
    <;> nlinarith [congrArg (fun z : ℝ ↦ z*b) (Real.sq_sqrt ha.le)]
  rw [he hx,he hy]
  nlinarith [Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]

theorem weight_integrable (hn : CollarMedium b n) (hm : CollarMedium b m) :
    IntegrableOn (fun x ↦ n x*quotient n m x) (ball (0:Plane) b) :=
  ((hn.1.mul (quotient_cont hn hm)).integrableOn_compact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

theorem area_energy (hn : CollarMedium b n) (hm : CollarMedium b m)
    (h : SantaloFormula b n X) (g : SantaloFormula b m Y) :
    Integrable (inflowSum n m X Y) (entrance b) ∧
      (∫ z, inflowSum n m X Y z ∂entrance b) = 2*π*opticalEnergy b n m := by
  obtain ⟨hi,ha⟩ := h _ (quotient_cont hn hm)
  obtain ⟨hj,hc⟩ := g _ (quotient_cont hm hn)
  refine ⟨hi.add hj,?_⟩
  unfold inflowSum opticalEnergy
  rw [integral_add hi hj,ha,hc,← mul_add,
    ← integral_add (weight_integrable hn hm) (weight_integrable hm hn)]
  congr 1
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  exact area_weight (hn.2.1 x (ball_subset_closedBall hx)) (hm.2.1 x (ball_subset_closedBall hx))

#print axioms area_weight
#print axioms weight_integrable
#print axioms area_energy
end Helmholtz.Simple.Rigidity
end
