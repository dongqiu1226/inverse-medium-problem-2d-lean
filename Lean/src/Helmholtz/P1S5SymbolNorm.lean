import Helmholtz.P1S5JointSpatial
import Helmholtz.P1S5Symbol

/-!
Class C. Lemma 5.9, source/main.tex 3086–3112.
Convert iterated coordinate derivatives into the operator norm of
the full iterated Fréchet derivative, on the same open disk.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1450000


def coordLift (i : Fin 2) : ℂ →L[ℝ] Plane →L[ℝ] ℂ :=
  ContinuousLinearMap.smulRightL ℝ Plane ℂ (EuclideanSpace.proj i)

def coordinateD (f : ScaledField) (h t : ℝ) (z : Plane) : Plane →L[ℝ] ℂ :=
  coordLift 0 (part 0 f h z t) + coordLift 1 (part 1 f h z t)

theorem coordinate_recover (f : ScaledField) (h t : ℝ) :
    fderiv ℝ (fun z => f h z t) = coordinateD f h t := by
  funext z
  apply ContinuousLinearMap.ext
  intro v
  conv_lhs => rw [coord_decomp v,map_add,map_smul,map_smul]
  rfl

variable {A : Set Plane} {p q : ℝ} {N : ℕ} {f g : ScaledField}

variable {z : Plane} {h : ℝ}

theorem Symbol.smooth (hf : Symbol A N p f) (hh : h ∈ Ioc 0 1) (hz : ‖z‖ < 1) (t : ℝ) :
    ContDiffAt ℝ N (fun u => f h u t) z := by
  induction N generalizing f p with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    refine ⟨{u : Plane | ‖u‖ < 1},near_unit hz,?_⟩
    exact fun u hu => ((hf.base.1 h hh u hu).atPoint t).continuousAt.continuousWithinAt
  | succ N ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨coordinateD f h t,?_,?_⟩
    · refine ⟨{u : Plane | ‖u‖ < 1},near_unit hz,?_⟩
      intro u hu
      rw [← coordinate_recover]
      exact ((hf.base.1 h hh u hu).atPoint t).hasFDerivAt
    exact ((coordLift 0).contDiff.contDiffAt.comp _ (ih (hf.next 0))).add
      ((coordLift 1).contDiff.contDiffAt.comp _ (ih (hf.next 1)))

theorem Symbol.bound_top (hf : Symbol A N p f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc 0 1, ∀ z ∈ A, ‖z‖ < 1 → ∀ t,
      ‖iteratedFDeriv ℝ N (fun u => f h u t) z‖ ≤ C*h^(p-(N:ℝ)) := by
  induction N generalizing f p with
  | zero =>
    obtain ⟨C,hC,hc⟩ := hf.base.2
    refine ⟨C,hC,?_⟩
    intro h hh z ha hz t
    rw [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero]
    exact hc h hh z ha hz t
  | succ N ih =>
    obtain ⟨C,hC,hc⟩ := ih (hf.next 0)
    obtain ⟨D,hD,hd⟩ := ih (hf.next 1)
    refine ⟨‖coordLift 0‖*C+‖coordLift 1‖*D,by positivity,?_⟩
    intro h hh z ha hz t
    have hx := (hf.next 0).smooth hh hz t
    have hy := (hf.next 1).smooth hh hz t
    have he : coordinateD f h t =
        (coordLift 0) ∘ (fun u => part 0 f h u t) +
          (coordLift 1) ∘ (fun u => part 1 f h u t) := rfl
    rw [← norm_iteratedFDeriv_fderiv,coordinate_recover,he,
      iteratedFDeriv_add_apply ((coordLift 0).contDiff.contDiffAt.comp _ hx)
        ((coordLift 1).contDiff.contDiffAt.comp _ hy)]
    refine (norm_add_le _ _).trans ((add_le_add
      (((coordLift 0).norm_iteratedFDeriv_comp_left hx (n:=N) le_rfl).trans
        (mul_le_mul_of_nonneg_left (hc h hh z ha hz t) (norm_nonneg _)))
      (((coordLift 1).norm_iteratedFDeriv_comp_left hy (n:=N) le_rfl).trans
        (mul_le_mul_of_nonneg_left (hd h hh z ha hz t) (norm_nonneg _)))).trans_eq ?_)
    rw [show p-((N+1:ℕ):ℝ)=p-1-(N:ℝ) by push_cast;ring]
    ring

theorem Symbol.restrict (hf : Symbol A N p f) {j : ℕ} (hj : j ≤ N) : Symbol A j p f := by
  induction N with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hj;exact hf
  | succ N ih =>
    by_cases he : j=N+1
    · subst j;exact hf
    exact ih hf.weaken (by omega)

#print axioms coordinate_recover
#print axioms Symbol.smooth
#print axioms Symbol.bound_top
#print axioms Symbol.restrict
end Helmholtz.P1S5Flow
end
