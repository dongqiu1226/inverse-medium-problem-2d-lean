import GeStencilError
import GeSpatialWords

/-!
Section 5, lines 1546–1555. Classification A/C.
Restrict a genuine two-variable C^(ℓ,β) function to arbitrary real
lines. Only ℓ iterated derivatives are taken. The real power m = ℓ+β
is preserved in the last derivative estimate.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

open Helmholtz.Concentration.BTwo.Ge

def HolderTop (w : Phase) (ℓ : ℕ) (β H : ℝ) : Prop :=
  ContDiff ℝ ℓ (Function.uncurry w) ∧ ∀ x y : Pair,
    ‖iteratedFDeriv ℝ ℓ (Function.uncurry w) x -
      iteratedFDeriv ℝ ℓ (Function.uncurry w) y‖ ≤ H*‖x-y‖^β

abbrev MultiP (n : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ Pair) ℝ

def applyVec (n : ℕ) (v : Pair) : MultiP n →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun A ↦ A (fun _ ↦ v)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : MultiP n →ₗ[ℝ] ℝ)
    (‖v‖^n) (fun A ↦ by
      simpa [mul_comm] using A.le_opNorm (fun _ ↦ v))

variable {w : Phase} {β H : ℝ} {ℓ n : ℕ}

theorem along_straight (x y u v : ℝ) :
    Straight (fun t : ℝ ↦ (x+t*u,y+t*v)) (u,v) := by
  intro t
  have h (a b : ℝ) : HasDerivAt (fun r ↦ a+r*b) b t := by
    simpa using (((hasDerivAt_id' t).mul_const b).const_add a)
  exact (h x u).prodMk (h y v)

theorem along_smooth (hw : HolderTop w ℓ β H) (x y u v : ℝ) :
    ContDiff ℝ ℓ (Along w x y u v) := by
  have ha : ContDiff ℝ ℓ (fun t : ℝ ↦ (x+t*u,y+t*v)) := by fun_prop
  exact hw.1.comp ha

theorem repeated_axis {f : Pair → ℝ} (hf : ContDiff ℝ ℓ f) (hn : n ≤ ℓ)
    (x v : Pair) : axisN f v n x = iteratedFDeriv ℝ n f x (fun _ ↦ v) := by
  induction n generalizing x with
  | zero => simp [axisN]
  | succ n ih =>
    have he : axisN f v n = applyVec n v ∘ iteratedFDeriv ℝ n f :=
      funext (fun y ↦ ih (by omega) y)
    have h₁ : ContDiff ℝ 1 (iteratedFDeriv ℝ n f) :=
      hf.iteratedFDeriv_right (by exact_mod_cast (show 1+n ≤ ℓ by omega))
    have h₂ := (applyVec n v).hasFDerivAt.comp x (h₁.differentiable one_ne_zero x).hasFDerivAt
    rw [axisN,he,axis,h₂.fderiv,iteratedFDeriv_succ_apply_left]
    rfl

theorem along_iterate (hw : HolderTop w ℓ β H) (x y u v s : ℝ) :
    iteratedDeriv ℓ (Along w x y u v) s =
      iteratedFDeriv ℝ ℓ (Function.uncurry w) (x+s*u,y+s*v) (fun _ ↦ (u,v)) := by
  have h := line_iterate (f := Function.uncurry w) (t := s)
    (along_straight x y u v) (NearC.of_contDiff hw.1 _) le_rfl
  exact h.trans (repeated_axis hw.1 le_rfl _ _)

theorem along_holder (hw : HolderTop w ℓ β H) (hH : 0 ≤ H) (hb : 0 < β)
    (x y u v : ℝ) {r : ℝ} (hu : u ∈ Icc 0 r) (hv : v ∈ Icc 0 r)
    (s : ℝ) (hs : 0 ≤ s) :
    |iteratedDeriv ℓ (Along w x y u v) s - iteratedDeriv ℓ (Along w x y u v) 0| ≤
      H*r^((ℓ:ℝ)+β)*s^β := by
  let a : Pair := (x+s*u,y+s*v)
  let b : Pair := (x,y)
  let A := iteratedFDeriv ℝ ℓ (Function.uncurry w) a -
    iteratedFDeriv ℝ ℓ (Function.uncurry w) b
  have hr : 0 ≤ r := hu.1.trans hu.2
  have hz : ‖(u,v)‖ ≤ r := by
    simp only [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hu.1,abs_of_nonneg hv.1]
    exact max_le hu.2 hv.2
  have ht : ‖a-b‖ ≤ s*r := by
    have he : a-b = s • (u,v) := by ext <;> simp [a,b,smul_eq_mul]
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left hz hs
  rw [along_iterate hw,along_iterate hw,zero_mul,zero_mul,add_zero,add_zero]
  rw [← Real.norm_eq_abs]
  change ‖A (fun _ ↦ (u,v))‖ ≤ _
  have hd := (hw.2 a b).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) ht hb.le) hH)
  have h₁ := A.le_opNorm (fun _ ↦ (u,v))
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h₁
  refine h₁.trans ((mul_le_mul hd (pow_le_pow_left₀ (norm_nonneg _) hz ℓ)
    (by positivity) (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow hs hr,Real.rpow_add_of_nonneg hr (by positivity) hb.le,
    Real.rpow_natCast]
  ring

#print axioms along_straight
#print axioms along_smooth
#print axioms repeated_axis
#print axioms along_iterate
#print axioms along_holder
end Helmholtz.Simple.PhaseLift.Single
end
