import HourDGeometry
import HourDEscape
import HourDifference

/-!
A small C^{l,β} perturbation, l ≥ 2, supplies all the geometric inputs
for the forward estimates. The support is allowed to reach radius 1.
The escape inequality is checked inside the disk with the original
derivative bound and outside it with the exact vacuum value.
-/
noncomputable section
open Set
open scoped ContDiff
open Helmholtz.Data (Medium Plane)
open Helmholtz.Simple.Diff
open Helmholtz.Nontrapping.PhysicalPrior (carrier C11)
open Helmholtz.Concentration.Virial
namespace Helmholtz.HourD

variable {l : ℕ} {β ε : ℝ} {u : Medium} {A : Set Medium}

theorem regular_jets (h : u ∈ regular l β ε) (j : ℕ) (hj : j ≤ l) (x : Plane) :
    ‖iteratedFDeriv ℝ j (fun z => u.n z - 1) x‖ ≤ ε := by
  obtain ⟨_,B,D,hD,hbd,hB,_⟩ := h
  have hs : B j ≤ ∑ k ∈ Finset.range (l+1), B k :=
    Finset.single_le_sum (f := B)
      (fun k hk => (norm_nonneg _).trans (hB k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) x))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact (hB _ hj x).trans (hs.trans ((le_add_of_nonneg_right hD).trans hbd))

theorem regular_two (hl : 2 ≤ l) (h : u ∈ regular l β ε) :
    ContDiff ℝ 2 (fun z => u.n z - 1) := by
  apply h.1.of_le
  exact_mod_cast hl

theorem regular_c11 (hl : 2 ≤ l) (h : u ∈ regular l β ε) : C11 ε u := by
  let f := fun z => u.n z - 1
  have hd : ContDiff ℝ 2 f := regular_two hl h
  have hg : ContDiff ℝ 1 (fderiv ℝ f) := hd.fderiv_right (by norm_num)
  have hh (x : Plane) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ε := by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact regular_jets h 2 hl x
  have hder (x : Plane) : HasFDerivAt (carrier u)
      (Complex.ofRealCLM.comp (fderiv ℝ f x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hd.differentiable (by norm_num) x).hasFDerivAt
  have he : 0 ≤ ε := (norm_nonneg _).trans (regular_pointwise h 0)
  refine ⟨fun x => ?_,fun x => (hder x).differentiableAt,?_⟩
  · change ‖((u.n x - 1 : ℝ) : ℂ)‖ ≤ ε
    rw [Complex.norm_real]
    exact regular_pointwise h x
  intro x y
  have hb := (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => hg.differentiable one_ne_zero p) (fun p _ => hh p) (mem_univ x) (mem_univ y)
  rw [(hder y).fderiv,(hder x).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hv := ((fderiv ℝ f y - fderiv ℝ f x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg v))
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,← map_sub,Complex.ofRealCLM_apply,Complex.norm_real]
  exact hv

theorem regular_gradient (hl : 2 ≤ l) (h : u ∈ regular l β ε) (x : Plane) :
    ‖fderiv ℝ u.n x‖ ≤ ε := by
  have he : 0 ≤ ε := (norm_nonneg _).trans (regular_pointwise h 0)
  have hd := (raw_lip he (regular_c11 hl h)).1.differentiable one_ne_zero x
  have hb := regular_jets h 1 (by omega) x
  rwa [norm_iteratedFDeriv_one,(hd.hasFDerivAt.sub_const 1).fderiv] at hb

theorem regular_radial (hl : 2 ≤ l) (he : ε ≤ 1/3) (h : u ∈ regular l β ε) (x : Plane) :
    1 ≤ 2*u.n x + fderiv ℝ u.n x x := by
  rcases le_or_gt ‖x‖ 1 with hx|hx
  · have hv := (fderiv ℝ u.n x).le_opNorm x
    have hb := regular_pointwise h x
    have hg := hv.trans (mul_le_mul (regular_gradient hl h x) hx (norm_nonneg _)
      ((norm_nonneg _).trans hb))
    rw [Real.norm_eq_abs] at hb hg
    linarith [(abs_le.mp hb).1,(abs_le.mp hg).1]
  rw [(exterior u).deriv hx,u.exterior x hx.le]
  norm_num

theorem geometry_regular (o : OpticalFacts) (hl : 2 ≤ l) (he : 0 ≤ ε) (hs : ε ≤ 1/3)
    (ha : A ⊆ regular l β ε) : Geometry A := by
  apply geometry_c11 o (a := 1-ε) (b := 1+ε) (by linarith) _ he
    (fun _ hu => regular_c11 hl (ha hu)) (radial_escape (fun _ hu => regular_radial hl hs (ha hu)))
  intro u hu x
  have hb := regular_pointwise (ha hu) x
  rw [Real.norm_eq_abs,abs_le] at hb
  constructor <;> linarith

#print axioms regular_c11
#print axioms geometry_regular
end Helmholtz.HourD
end
