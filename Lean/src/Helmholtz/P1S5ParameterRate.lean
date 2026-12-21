import Helmholtz.P1S5RealRate
import Helmholtz.P1S5Costs

/-!
Class C. Lemma 5.9, source/main.tex 3086–3118.
Rescaled polynomial metric jets. Differentiate the scalar parameter
first and then take spatial jets in the operator norm.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1450000


abbrev ParamField := ℝ → Plane → ℝ → ℝ

def ParamRate (N : ℕ) (p : ℝ) (u : ParamField) :=
  (∀ h z, ∀ i : ℕ, ContDiff ℝ i (u h z)) ∧
  ∀ i j : ℕ, j ≤ N → ∃ C : ℝ, 0 ≤ C ∧
    ∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ < 1 → ∀ t : ℝ, |t| ≤ 1 →
      ContDiffAt ℝ j (fun y => iteratedDeriv i (u h y) t) z ∧
      ‖iteratedFDeriv ℝ j (fun y => iteratedDeriv i (u h y) t) z‖ ≤ C*h^(p-(j:ℝ))

variable {N : ℕ} {p : ℝ} {f : RealField} {u v : ParamField}

theorem Rate.monomial (hf : Rate N p f) (r : ℕ) :
    ParamRate N p (fun h z t => t^r * f h z) := by
  refine ⟨fun h z i => by fun_prop,?_⟩
  intro i j hj
  have ha : ContDiff ℝ i (fun t : ℝ => t^r) := by fun_prop
  obtain ⟨C,hC,hb⟩ := hf.2 j hj
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (ContDiff.continuous_iteratedDeriv' i ha).continuousOn
  refine ⟨|M| * C,by positivity,?_⟩
  intro h hh z hz t ht
  have he : (fun y => iteratedDeriv i (fun s : ℝ => s^r*f h y) t) =
      iteratedDeriv i (fun s : ℝ => s^r) t • f h := by
    funext y
    exact iteratedDeriv_mul_const_field (fun s : ℝ => s^r) (f h y)
  have hc : ContDiffAt ℝ j (f h) z := (hf.1 h hh z hz).of_le (by exact_mod_cast hj)
  rw [he]
  refine ⟨contDiffAt_const.smul hc,?_⟩
  rw [iteratedFDeriv_const_smul_apply hc,norm_smul,mul_assoc]
  exact mul_le_mul ((hM t (abs_le.mp ht)).trans (le_abs_self _))
    (hb h hh z hz) (norm_nonneg _) (abs_nonneg _)

theorem ParamRate.add (hu : ParamRate N p u) (hv : ParamRate N p v) :
    ParamRate N p (fun h z t => u h z t + v h z t) := by
  refine ⟨fun h z i => (hu.1 h z i).add (hv.1 h z i),?_⟩
  intro i j hj
  obtain ⟨C,hC,hb⟩ := hu.2 i j hj
  obtain ⟨D,hD,hd⟩ := hv.2 i j hj
  refine ⟨C+D,by positivity,?_⟩
  intro h hh z hz t ht
  have he : (fun y => iteratedDeriv i (fun s => u h y s + v h y s) t) =
      fun y => iteratedDeriv i (u h y) t + iteratedDeriv i (v h y) t := by
    funext y
    exact iteratedDeriv_add (hu.1 h y i).contDiffAt (hv.1 h y i).contDiffAt
  obtain ⟨hf,hf'⟩ := hb h hh z hz t ht
  obtain ⟨hg,hg'⟩ := hd h hh z hz t ht
  rw [he]
  refine ⟨hf.add hg,?_⟩
  rw [fun_iteratedFDeriv_add_apply hf hg,add_mul]
  exact (norm_add_le _ _).trans (add_le_add hf' hg')

theorem ParamRate.uniform (hu : ParamRate N p u) :
    ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Ioc 0 1, ∀ i ≤ N, ∀ j ≤ N,
      ∀ z : Plane, ‖z‖ < 1 → ∀ t : ℝ, |t| ≤ 1 →
      ‖iteratedFDeriv ℝ j (fun y => iteratedDeriv i (u h y) t) z‖ ≤ C*h^(p-(j:ℝ)) := by
  have ha (i j : ℕ) : ∃ C : ℝ, j ≤ N → ∀ h ∈ Ioc 0 1,
      ∀ z : Plane, ‖z‖ < 1 → ∀ t : ℝ, |t| ≤ 1 →
      ‖iteratedFDeriv ℝ j (fun y => iteratedDeriv i (u h y) t) z‖ ≤ C*h^(p-(j:ℝ)) := by
    by_cases hj : j ≤ N
    · obtain ⟨C,_,hC⟩ := hu.2 i j hj
      exact ⟨C,fun _ h hh z hz t ht => (hC h hh z hz t ht).2⟩
    exact ⟨0,fun h => (hj h).elim⟩
  choose C hC using ha
  refine ⟨cap N C+1,by linarith [cap_nonneg N C],?_⟩
  intro h hh i hi j hj z hz t ht
  have hp := hh.1
  exact (hC i j hj h hh z hz t ht).trans (mul_le_mul_of_nonneg_right
    (by linarith [le_cap hi hj C]) (by positivity))

#print axioms Rate.monomial
#print axioms ParamRate.add
#print axioms ParamRate.uniform
end Helmholtz.P1S5Flow
end
