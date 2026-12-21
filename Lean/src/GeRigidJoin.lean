import GeRigidPrimitive

/-!
Lemmas 5.3 and 5.9. Classification C.
An admissible C¹ join of two disk paths, with vanishing derivative
from either side at the midpoint.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

variable {b t : ℝ} {x y z : Plane} {γ η : Arc} {q : ℝ → ℝ}

def density (n : Index) (γ : Arc) (t : ℝ) := Real.sqrt (n (γ t))*spd γ t

def joined (γ η : Arc) : Arc := fun t ↦ γ (arrive t) + (η (depart t)-η 0)

theorem timed_path (h : Admissible b x y γ) (hq : Clock q) :
    Admissible b x y (γ ∘ q) := by
  refine ⟨h.1.comp hq.1.contDiffOn hq.2.1,?_,?_,h.2.2.2.comp hq.2.1⟩
  · simpa [hq.2.2.1] using h.2.1
  · simpa [hq.2.2.2.1] using h.2.2.1

theorem timed_derivative (h : Admissible b x y γ) (hq : Clock q)
    (ht : t ∈ seg) :
    HasDerivWithinAt (γ ∘ q) (deriv q t • derivWithin γ seg (q t)) seg t := by
  have hh := (h.1.differentiableOn one_ne_zero (q t) (hq.2.1 ht)).hasDerivWithinAt
  exact hh.scomp t (hq.1.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt hq.2.1

theorem timed_density (h : Admissible b x y γ) (hq : Clock q) (n : Index)
    (ht : t ∈ seg) : density n (γ ∘ q) t = density n γ (q t)*deriv q t := by
  simp only [density,spd,(timed_derivative h hq ht).derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht),norm_smul,Real.norm_of_nonneg (hq.2.2.2.2 _ ht),
    Function.comp_apply]
  ring

theorem timed_length (h : Admissible b x y γ) (hq : Clock q)
    {n : Index} (hn : ContinuousOn n (disk b)) :
    length n (γ ∘ q) = length n γ := by
  have hc : ContinuousOn (density n γ) seg :=
    (hn.comp h.1.continuousOn h.2.2.2).sqrt.mul
      (h.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).norm
  refine Eq.trans ?_ (clock_integral hc hq)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun _ ht ↦ timed_density h hq n ht

theorem join_path (h : Admissible b x y γ) (g : Admissible b y z η) :
    Admissible b x z (joined γ η) := by
  have h₁ := timed_path h arrive_clock
  have h₂ := timed_path g depart_clock
  refine ⟨h₁.1.add (h₂.1.sub contDiffOn_const),?_,?_,?_⟩
  · simp [joined,arrive_clock.2.2.1,depart_clock.2.2.1,h.2.1]
  · rw [joined,arrive_clock.2.2.2.1,depart_clock.2.2.2.1,h.2.2.1,g.2.1,g.2.2.1]
    abel
  intro t ht
  rcases stop_split t with ⟨ha,_⟩|⟨ha,_⟩
  · simpa [joined,ha] using (h.2.2.2 (arrive_clock.2.1 ht))
  · rw [joined,ha,h.2.2.1,g.2.1,show y+(η (depart t)-y) = η (depart t) by abel]
    exact g.2.2.2 (depart_clock.2.1 ht)

#print axioms timed_path
#print axioms timed_derivative
#print axioms timed_density
#print axioms timed_length
#print axioms join_path
end Helmholtz.Simple.Rigidity
end
