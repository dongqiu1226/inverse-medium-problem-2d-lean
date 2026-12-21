import Helmholtz.P1S5RealRate
import Helmholtz.P1S5Costs

/-!
Class C. Lemma 5.9, source/main.tex 3118–3127.
Uniform spatial estimates on finite sums of real metric coefficients.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1450000


variable {p : ℝ} {N : ℕ} {f g : RealField}

theorem Rate.add (hf : Rate N p f) (hg : Rate N p g) :
    Rate N p (fun h z => f h z + g h z) := by
  refine ⟨fun h hh z hz => (hf.1 h hh z hz).add (hg.1 h hh z hz),?_⟩
  intro j hj
  obtain ⟨C,hC,hb⟩ := hf.2 j hj
  obtain ⟨M,hM,he⟩ := hg.2 j hj
  refine ⟨C+M,by positivity,?_⟩
  intro h hh z hz
  have hd : ContDiffAt ℝ j (f h) z := (hf.1 h hh z hz).of_le (by exact_mod_cast hj)
  have hd' : ContDiffAt ℝ j (g h) z := (hg.1 h hh z hz).of_le (by exact_mod_cast hj)
  rw [fun_iteratedFDeriv_add_apply hd hd',add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb h hh z hz) (he h hh z hz))

theorem Rate.sum {ι : Type*} {s : Finset ι} {u : ι → RealField}
    (hu : ∀ i ∈ s, Rate N p (u i)) :
    Rate N p (fun h z => ∑ i ∈ s, u i h z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨fun _ _ _ _ => contDiffAt_const,?_⟩
    intro j _
    exact ⟨0,le_rfl,fun _ _ _ _ => by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu _ (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)))

theorem Rate.uniform (hf : Rate N p f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h ∈ Ioc 0 1, ∀ j ≤ N, ∀ z : Plane, ‖z‖ < 1 →
      ‖iteratedFDeriv ℝ j (f h) z‖ ≤ A*h^(p-(j:ℝ)) := by
  have ha (j : ℕ) : ∃ C : ℝ, j ≤ N → ∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ < 1 →
      ‖iteratedFDeriv ℝ j (f h) z‖ ≤ C*h^(p-(j:ℝ)) := by
    by_cases hj : j ≤ N
    · obtain ⟨C,_,hC⟩ := hf.2 j hj
      exact ⟨C,fun _ => hC⟩
    exact ⟨0,fun h => (hj h).elim⟩
  choose C hC using ha
  refine ⟨cap N (fun i _ => C i),cap_nonneg _ _,?_⟩
  intro h hh j hj z hz
  have hp := hh.1
  exact (hC j hj h hh z hz).trans (mul_le_mul_of_nonneg_right
    (le_cap hj hj (fun i _ => C i)) (by positivity))

#print axioms Rate.add
#print axioms Rate.sum
#print axioms Rate.uniform
end Helmholtz.P1S5Flow
end
