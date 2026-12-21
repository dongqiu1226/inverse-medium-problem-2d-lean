import CnCylinder
import CnMetric
import PlanarInverseAPI
import SmoothDerivatives

/-!
Lemma 2.1. Smooth strictly convex function for C¹,¹ coefficients. The perturbed coefficient has no second-derivative hypothesis. The local inverse function step uses the planar Mathlib realization. The two remaining non-library inputs concern the classical curve flow and signed collars.
-/
noncomputable section
open Set Filter
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Evolution

theorem family_C11 (hT : SurfaceTheorem) (hD : SignedCollar)
    {A : Set Fn} {C R : ℝ} (ha : compactC1 A) (hne : A.Nonempty)
    (hm : ∀ m ∈ A, Coefficient m C) (hf : ∀ m ∈ A, flatOutside m 1)
    (hl : ∀ m ∈ A, leaves m 1) (hR : 1 < R) :
    ∃ (d : ℝ) (K : Finset Fn), 0 < d ∧ K.Nonempty ∧
      (∀ g ∈ K, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
        ∀ x : Plane, R+2 ≤ ‖x‖ → g x = 0) ∧
      (∀ k : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ g ∈ K, ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ M) ∧
      ∀ m ∈ A, ∃ g ∈ K, ∀ x : Plane, ‖x‖ ≤ R → Positive m g d x :=
  smooth_family ha hne hm hf hl (by linarith : 0 ≤ R) (by linarith : R < R+1)
    (by linarith) planar_inverse (circle_existence hT hD (by linarith))

theorem convex_C11 (hT : SurfaceTheorem) (hD : SignedCollar)
    {m : Fn} {C R : ℝ} (hm : Coefficient m C) (hf : flatOutside m 1)
    (hl : leaves m 1) (hR : 1 < R) :
    ∃ (f : Fn) (ε c : ℝ), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ 0 < ε ∧ 0 < c ∧
      ∀ n : Fn, NearBall m n R ε → ConvexBall n f R c := by
  let A : Set Fn := {m}
  have hmem : m ∈ A := rfl
  have he {n : Fn} (hn : n ∈ A) : n = m := hn
  have h₁ : ∀ n ∈ A, Coefficient n C := fun n hn => (he hn).symm ▸ hm
  have h₂ : ∀ n ∈ A, flatOutside n 1 := fun n hn => (he hn).symm ▸ hf
  have h₃ : ∀ n ∈ A, leaves n 1 := fun n hn => (he hn).symm ▸ hl
  obtain ⟨d,K,hd,_,hs,_,hu⟩ :=
    family_C11 hT hD (compact_one m) ⟨m,hmem⟩ h₁ h₂ h₃ hR
  obtain ⟨g,hg,hg'⟩ := hu m hmem
  obtain ⟨ε,c,hε,hc,hv⟩ := robust_ball (of_coefficient hm) (by linarith) hd hg'
  exact ⟨g,ε,c,(hs g hg).1,(hs g hg).2.1,hε,hc,fun n hn => (hv n hn).2⟩

#print axioms family_C11
#print axioms convex_C11

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
