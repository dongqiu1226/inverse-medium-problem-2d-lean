import Helmholtz.Interfaces

/-!
Class C. Lemma 5.5, source/main.tex 1665–1668.
Use the actual SimpleFamily definition. Even when l=4 and β=1 the
fourth derivative has a uniform Lipschitz bound. Higher orders only
require the mean value theorem through order five.
-/
noncomputable section
namespace Helmholtz.P1S5Prior
open Helmholtz.Data Helmholtz.Interfaces Set
set_option maxHeartbeats 1300000

abbrev Der (i : ℕ) := Plane [×i]→L[ℝ] ℝ
abbrev Jet := (i : Fin 5) → Der i.val
def jet (f : Plane → ℝ) (x : Plane) : Jet := fun i => iteratedFDeriv ℝ i.val f x

theorem finite_der (i : ℕ) : FiniteDimensional ℝ (Der i) := by
  induction i with
  | zero =>
    let e := continuousMultilinearCurryFin0 ℝ Plane ℝ
    exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective
  | succ i ih =>
    letI := ih
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => Plane) ℝ
    exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective

theorem proper_jet : ProperSpace Jet := by
  letI (i : Fin 5) : FiniteDimensional ℝ (Der i.val) := finite_der i.val
  exact FiniteDimensional.proper ℝ Jet

theorem lift_bound {f : Plane → ℝ} {l : ℕ} (hf : ContDiff ℝ l f) {B : ℝ}
    (hb : ∀ j : ℕ, j ≤ l → ∀ x, ‖iteratedFDeriv ℝ j (fun y => f y - 1) x‖ ≤ B)
    (i : ℕ) (hi : i ≤ l) (x : Plane) : ‖iteratedFDeriv ℝ i f x‖ ≤ B+1 := by
  have h := hb i hi x
  by_cases hz : i = 0
  · subst i
    rw [norm_iteratedFDeriv_zero] at h ⊢
    exact (norm_le_norm_sub_add (f x) 1).trans (by simpa only [norm_one] using add_le_add_left h 1)
  have hd : ContDiff ℝ i f := hf.of_le (by exact_mod_cast hi)
  change ‖iteratedFDeriv ℝ i (f - fun _ => 1) x‖ ≤ B at h
  rw [iteratedFDeriv_sub hd contDiff_const,Pi.sub_apply,
    iteratedFDeriv_const_of_ne hz,Pi.zero_apply,sub_zero] at h
  exact h.trans (le_add_of_nonneg_right zero_le_one)

theorem uniform_fourth {S : Set Medium} (hs : SimpleFamily S) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n ∈ S, ContDiff ℝ 4 n.n ∧
      (∀ i : ℕ, i ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ i n.n x‖ ≤ B) ∧
      ∀ i : ℕ, i ≤ 4 → ∀ x y,
        ‖iteratedFDeriv ℝ i n.n x - iteratedFDeriv ℝ i n.n y‖ ≤ B*‖x-y‖ := by
  obtain ⟨l,β,M,_,hβ,h₀,hM,hS⟩ := hs.1
  have hl : 4 ≤ l := by exact_mod_cast (by linarith : (4:ℝ) ≤ (l:ℝ))
  refine ⟨M+1,by linarith,?_⟩
  intro n hn
  obtain ⟨hd,hb,hh⟩ := hS n hn
  have hd' : ContDiff ℝ 4 n.n := hd.of_le (by exact_mod_cast hl)
  refine ⟨hd',fun i hi => lift_bound hd hb i (hi.trans hl),?_⟩
  intro i hi x y
  rcases (hi.trans hl).eq_or_lt with he|he
  · subst i
    have h₁ : β = 1 := by
      have h₄ : (l:ℝ) ≤ 4 := by exact_mod_cast hi
      linarith
    have h := hh x y
    rw [h₁,Real.rpow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hf := (contDiff_nat_iff_continuous_differentiable.mp hd).2 i he
  have hu (z : Plane) (_ : z ∈ univ) :
      ‖fderiv ℝ (iteratedFDeriv ℝ i n.n) z‖ ≤ M+1 := by
    rw [norm_fderiv_iteratedFDeriv]
    exact lift_bound hd hb _ he z
  exact (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf z) hu (mem_univ y) (mem_univ x)

#print axioms finite_der
#print axioms proper_jet
#print axioms lift_bound
#print axioms uniform_fourth
end Helmholtz.P1S5Prior
end
