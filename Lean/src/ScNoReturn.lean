import EscapeMetric
import CnFlowStability

/-!
Lemma 2.1 consequences, lines 406–414, and Lemmas 4.6–4.8.
The two times need not be opposite or have the same sign.
The momentum is not normalized to the unit cosphere.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph


variable {m : Fn} {X P : ℝ → Plane} {s t : ℝ}

theorem shift_solution (ho : solves m X P) (a : ℝ) :
    solves m (fun r ↦ X (a+r)) (fun r ↦ P (a+r)) := by
  intro r
  obtain ⟨hx,v,hp,hv⟩ := ho (a+r)
  have h : HasDerivAt (fun u : ℝ ↦ a+u) 1 r := (hasDerivAt_id' r).const_add a
  constructor
  · simpa only [Function.comp_def,one_smul] using hx.scomp r h
  · exact ⟨v,by simpa only [Function.comp_def,one_smul] using hp.scomp r h,hv⟩

/-- Equation at line 412 includes the momentum reversal. Equality of the
two projected positions alone does not yield this conclusion. -/
theorem reverse_at_midpoint (hu : AllUnique m) (ho : solves m X P)
    (hx : X s = X t) (hp : P s = -P t) : P ((s+t)/2) = 0 := by
  have hh := hu _ _ _ _ (shift_solution ho s) (reverse_orbit (shift_solution ho t))
    (by simpa only [add_zero,neg_zero] using hx)
    (by simpa only [add_zero,neg_zero] using hp) ((t-s)/2)
  have he : P (s + (t-s)/2) = -P (t + -((t-s)/2)) := hh.2
  rw [show s + (t-s)/2 = (s+t)/2 by ring,
    show t + -((t-s)/2) = (s+t)/2 by ring] at he
  have hz : (2:ℝ) • P ((s+t)/2) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp he
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem mass_anywhere {E : ℝ} (hd : Differentiable ℝ m) (hm : ∀ x, 0 < m x)
    (ho : solves m X P) (he : energy m X P 0 = E) (u : ℝ) :
    ‖P u‖^2 = E*m (X u) := by
  have h : energy m X P u = E :=
    (energy_conserved hd hm ho 0 u).trans he
  exact (div_eq_iff (hm (X u)).ne').mp h

theorem no_reversed_return (hu : AllUnique m) (hd : Differentiable ℝ m)
    (hm : ∀ x, 0 < m x) (ho : solves m X P) (he : 0 < energy m X P 0)
    (hx : X s = X t) : P s ≠ -P t := by
  intro hp
  have hz := reverse_at_midpoint hu ho hx hp
  have h := mass_anywhere hd hm ho rfl ((s+t)/2)
  rw [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
  exact (mul_pos he (hm _)).ne h

theorem return_momenta (hu : AllUnique m) (hd : Differentiable ℝ m)
    (hm : ∀ x, 0 < m x) (ho : solves m X P) (he : 0 < energy m X P 0)
    (hx : X s = X t) : ‖P s‖ = ‖P t‖ ∧ 0 < ‖P s + P t‖ := by
  constructor
  · have h : ‖P s‖^2 = ‖P t‖^2 := by
      rw [mass_anywhere hd hm ho rfl s,mass_anywhere hd hm ho rfl t,hx]
    nlinarith [norm_nonneg (P s),norm_nonneg (P t)]
  · exact norm_pos_iff.mpr
      (fun hn ↦ no_reversed_return hu hd hm ho he hx (eq_neg_iff_add_eq_zero.mpr hn))

theorem actual_continuous {z : ℝ → State} (ho : actual m z) : Continuous z := by
  apply continuous_iff_continuousAt.mpr
  intro u
  obtain ⟨hx,_,hp,_⟩ := ho u
  exact hx.continuousAt.prodMk hp.continuousAt

#print axioms shift_solution
#print axioms reverse_at_midpoint
#print axioms mass_anywhere
#print axioms no_reversed_return
#print axioms return_momenta
#print axioms actual_continuous

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
