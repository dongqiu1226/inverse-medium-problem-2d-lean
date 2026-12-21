import CnExtended
import CnLogScale

/-!
Appendix A, lines 2689–2696. Integrable positive coefficient in Gronwall may grow linearly in r. The approximation error exp(−r²) still forces equality.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace

open Coarse

variable {a t E : ℝ} {b d : ℝ → ℝ}

theorem integral_prim {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℝ → F} (h : Continuous f) (a t : ℝ) :
    (∫ s in a..t, f s) = prim f t - prim f a := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ prim_deriv h s)
    (h.intervalIntegrable a t)]

theorem gronwall (ht : a ≤ t) (hb : Continuous b) (hd : Continuous d)
    (hn : ∀ s ∈ Icc a t, 0 ≤ b s)
    (hi : ∀ s ∈ Icc a t, d s ≤ E + ∫ u in a..s, b u*d u) :
    d t ≤ E * Real.exp (∫ s in a..t, b s) := by
  let D := fun s ↦ E + (prim (fun u ↦ b u*d u) s - prim (fun u ↦ b u*d u) a)
  let W := fun s ↦ D s * Real.exp (-(prim b s))
  have hc : Continuous (fun u => b u * d u) := hb.mul hd
  have hv (s : ℝ) : HasDerivAt W
      ((b s*d s)*Real.exp (-(prim b s)) + D s*(Real.exp (-(prim b s))*(-b s))) s :=
    (((prim_deriv hc s).sub_const _).const_add E).mul (prim_deriv hb s).neg.exp
  have hm (s : ℝ) (hs : s ∈ Icc a t) : d s ≤ D s := by
    simpa only [integral_prim hc,D] using hi s hs
  have hw : AntitoneOn W (Icc a t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun s _ ↦ (hv s).continuousAt.continuousWithinAt
    · exact fun s _ ↦ (hv s).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hv s).deriv]
      have h₁ := mul_nonneg (mul_nonneg (hn s hs') (sub_nonneg.mpr (hm s hs')))
        (Real.exp_pos (-(prim b s))).le
      nlinarith only [h₁]
  have hu : W t ≤ W a := hw ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
  have hz : D a = E := by simp only [D,sub_self,add_zero]
  apply (hm t ⟨ht,le_rfl⟩).trans
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-(prim b t)))
  unfold W at hu
  rw [hz] at hu
  rw [integral_prim hb,mul_assoc,← Real.exp_add,
    show prim b t - prim b a + -prim b t = -prim b a by ring]
  exact hu

theorem exp_cancel {A B D : ℝ} (hA : 0 ≤ A)
    (hu : ∀ r : ℝ, 1 ≤ r → D ≤ A*rate r * Real.exp (B*r)) : D ≤ 0 := by
  by_contra! hd
  let r := max 1 (max (B+1) (A/D))
  have hr : 1 ≤ r := le_max_left _ _
  have hb : B+1 ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have ha : A/D ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  have hp : 0 < r := by linarith
  have he : -(r^2)+B*r ≤ -r := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) hp.le]
  have hi := hu r hr
  rw [rate,mul_assoc,← Real.exp_add] at hi
  have hl := hi.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hA)
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at hl
  have hg : r < Real.exp r := by linarith [Real.add_one_le_exp r]
  have ha' : A ≤ D*r := by simpa only [mul_comm] using (div_le_iff₀ hd).mp ha
  exact (not_lt.mpr hl) (ha'.trans_lt (mul_lt_mul_of_pos_left hg hd))

#print axioms integral_prim
#print axioms gronwall
#print axioms exp_cancel

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
