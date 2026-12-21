import CnHfiveConvex
import CnClassicalC11

/-!
Lemma 2.1, lines 395–402, with the continuous Sobolev representative and the Fourier convention of CnHarmonic. Nontrapping is required only for the second conclusion. No common bound on the Lipschitz constants of the smoothed family is assumed.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Trace


open Evolution

variable {m : Fn} {a b M : ℝ}

theorem first_bounds (ha : 0 < a) (hp : ∀ x, a ≤ m x) (hb : ∀ x, m x ≤ b)
    (hf : flatOutside m 1) (hd : ContDiff ℝ 1 m) : ∃ C : ℝ, Bounds m C := by
  have hs : HasCompactSupport (fderiv ℝ m) := by
    have hz := Moser.exterior_zero (g := m) (a := 1) (R := 1) hf
    have he : Function.support (fderiv ℝ m) ⊆ Metric.closedBall (0:Plane) 1 := by
      intro p h
      simp only [Metric.mem_closedBall,dist_zero_right]
      exact le_of_not_gt (fun hx ↦ h (hz p hx))
    exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal he Metric.isClosed_closedBall)
  obtain ⟨L,hL,hl⟩ := global_bound (hd.continuous_fderiv one_ne_zero) hs
  refine ⟨max 1 (max b (max (1/a) L)),le_max_left _ _,fun x ↦ ha.trans_le (hp x),
    fun x ↦ le_max_of_le_right (le_max_of_le_left (hb x)),?_,?_⟩
  · intro x
    exact le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_left (one_div_le_one_div_of_le ha (hp x))))
  · intro x
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (hl x)))

def LocalPotential (m : Fn) :=
  ∀ R : ℝ, 1 < R → ∃ (f : Fn) (ε c : ℝ), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    0 < ε ∧ 0 < c ∧ ∀ n : Fn, NearBall m n R ε → ConvexBall n f R c

theorem metric_class (hPeano : LinearPeano) (hT : SurfaceTheorem) (hD : SignedCollar)
    (hi : Inversion) (hP : Plancherel) (hS : PartialSchwartz)
    (hd : Differentiation) (hc : Convolution) (hD' : SmoothDerivative)
    (hE : Embedding) (hC : Composition)
    (ha : 0 < a) (hp : ∀ x, a ≤ m x) (hb : ∀ x, m x ≤ b)
    (hf : flatOutside m 1)
    (h : (∃ C, Coefficient m C) ∨ (Continuous m ∧ Hfive (contrast m) M)) :
    CompleteFlow m ∧ ((∀ R : ℝ, 0 < R → leaves m R) → LocalPotential m) := by
  rcases h with ⟨C,hm⟩ | ⟨hcm,h₅⟩
  · exact ⟨flow_C11 hPeano hm,fun hl R hR ↦ convex_C11 hT hD hm hf (hl 1 zero_lt_one) hR⟩
  · obtain ⟨w,hw⟩ := radial_weight
    obtain ⟨h₁,h₂⟩ := admits_of_sobolev hi hP hS hd hc hD' hE hC hw hcm
      (fun x ↦ ha.trans_le (hp x)) hf h₅
    obtain ⟨C,hm⟩ := first_bounds ha hp hb hf h₁
    exact ⟨complete_flow hPeano hm h₁ (unit_unique hm h₁ h₂),
      fun hl R hR ↦ convex_Hfive hT hD hi hP hS hd hc hD' hE hC hm hcm hf h₅
        hR (hl (R+2) (by linarith))⟩

#print axioms first_bounds
#print axioms metric_class

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
