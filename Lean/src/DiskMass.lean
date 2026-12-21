import HelmholtzDifference

/- Squared local L² norms with the disk measure. Finiteness of all
integrals on the two sides is proved before applying integral_mono. -/
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.LocalResolvent
open Virial

def diskMeasure (R : ℝ) : Measure Plane := volume.restrict (closedBall (0:Plane) R)
def mass (R : ℝ) (u : Wave) := ∫ x, ‖u x‖^2 ∂diskMeasure R
def squareOn (R : ℝ) (u : Wave) : Prop :=
  AEStronglyMeasurable u (diskMeasure R) ∧ Integrable (fun x => ‖u x‖^2) (diskMeasure R)

variable {R : ℝ} {u v : Wave} {m n : Density}

theorem mass_nonneg (R : ℝ) (u : Wave) : 0 ≤ mass R u :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem squared_sub (z w : ℂ) :
    ‖z-w‖^2 ≤ 2*(‖z‖^2+‖w‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z w) 2
  linarith [sq_nonneg (‖z‖-‖w‖)]

theorem squareOn.sub (hu : squareOn R u) (hv : squareOn R v) : squareOn R (u-v) := by
  have hs : AEStronglyMeasurable (u-v) (diskMeasure R) := hu.1.sub hv.1
  refine ⟨hs,?_⟩
  apply ((hu.2.add hv.2).const_mul (2:ℝ)).mono' (by simpa only [sq] using! hs.norm.mul hs.norm)
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact squared_sub (u x) (v x)

theorem mass_sub (hu : squareOn R u) (hv : squareOn R v) :
    mass R (u-v) ≤ 2*(mass R u+mass R v) := by
  have h := integral_mono (hu.sub hv).2 ((hu.2.add hv.2).const_mul (2:ℝ))
    (fun x => squared_sub (u x) (v x))
  have h' : mass R (u-v) ≤ ∫ x, 2*(‖u x‖^2+‖v x‖^2) ∂diskMeasure R := h
  rw [integral_const_mul,integral_add hu.2 hv.2] at h'
  exact h'

theorem transfer_mass (hu : squareOn R u) (hv : squareOn R v) :
    mass R v ≤ 2*(mass R u + mass R (v-u)) := by
  have h₁ := mass_sub hu (hu.sub hv)
  have h₂ : mass R (u-v) = mass R (v-u) := by
    unfold mass
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp only [Pi.sub_apply,norm_sub_rev (u x)]
  rw [sub_sub_cancel,h₂] at h₁
  exact h₁

theorem error_mass {δ : ℝ} (hm : Continuous m) (hn : Continuous n)
    (hh : ∀ x, |n x-m x| ≤ δ) (hv : squareOn R v) :
    squareOn R (errorSource m n v) ∧ mass R (errorSource m n v) ≤ δ^2*mass R v := by
  have hc : Continuous (fun x => (n x:ℂ)-(m x:ℂ)) :=
    (Complex.continuous_ofReal.comp hn).sub (Complex.continuous_ofReal.comp hm)
  have hs : AEStronglyMeasurable (errorSource m n v) (diskMeasure R) :=
    hc.aestronglyMeasurable.mul hv.1
  have ht := hv.2.const_mul (δ^2)
  have hi : Integrable (fun x => ‖errorSource m n v x‖^2) (diskMeasure R) := by
    apply ht.mono' (by simpa only [sq] using! hs.norm.mul hs.norm)
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact errorSource_pointwise hh v x
  refine ⟨⟨hs,hi⟩,?_⟩
  have hu : mass R (errorSource m n v) ≤ ∫ x, δ^2*‖v x‖^2 ∂diskMeasure R :=
    integral_mono hi ht (errorSource_pointwise hh v)
  rw [integral_const_mul] at hu
  exact hu

#print axioms mass_nonneg
#print axioms squared_sub
#print axioms squareOn.sub
#print axioms mass_sub
#print axioms transfer_mass
#print axioms error_mass
end Helmholtz.Concentration.LocalResolvent
end
