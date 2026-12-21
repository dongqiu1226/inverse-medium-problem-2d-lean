import Helmholtz.P1S4Mean
import Helmholtz.P1S4Interpolate
import NextB2Atlas

/-! Uniform C¹ and C² interpolation at order 5, including the
C⁴,¹ endpoint. Scale the j-th sup norm by h^(j+1). The mean over
the ball of radius h and four first-difference inequalities then
give a finite system with constants independent of h. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Scales
open Helmholtz.Data Helmholtz.Interfaces
open Helmholtz.P1S4Mean (unitArea unit_pos area area_pos volume_eq interpolation)
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff
set_option maxHeartbeats 2900000

variable {S : Set Medium} {a b : Medium} {f : Plane → ℝ} {j : ℕ} {h M : ℝ}

def jetNorm (f : Plane → ℝ) (j : ℕ) :=
  sSup (range fun x => ‖iteratedFDeriv ℝ j f x‖)

structure Prior (f : Plane → ℝ) (M : ℝ) : Prop where
  smooth : ContDiff ℝ 4 f
  nonneg : 0 ≤ M
  bounded : ∀ j : ℕ, j ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ M
  last : ∀ x y, ‖iteratedFDeriv ℝ 4 f x - iteratedFDeriv ℝ 4 f y‖ ≤ M*‖x-y‖

theorem uniform (hs : SimpleFamily S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ S, ∀ b ∈ S, Prior (perturbE a b) M := by
  obtain ⟨B,hB,hb⟩ := P1S5Prior.uniform_fourth hs
  refine ⟨B+B,by linarith,?_⟩
  intro a ha b hc
  obtain ⟨h₁,p₁,q₁⟩ := hb a ha
  obtain ⟨h₂,p₂,q₂⟩ := hb b hc
  have he (i : ℕ) (hi : i ≤ 4) : iteratedFDeriv ℝ i (perturbE a b) =
      iteratedFDeriv ℝ i a.n - iteratedFDeriv ℝ i b.n :=
    iteratedFDeriv_sub (h₁.of_le (by exact_mod_cast hi)) (h₂.of_le (by exact_mod_cast hi))
  refine ⟨h₁.sub h₂,by linarith,?_,?_⟩
  · intro i hi x
    rw [he i hi,Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add (p₁ i hi x) (p₂ i hi x))
  intro x y
  rw [he 4 le_rfl,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (q₁ 4 le_rfl x y) (q₂ 4 le_rfl x y))

theorem Prior.point (p : Prior f M) (hj : j ≤ 4) (x : Plane) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ jetNorm f j := by
  unfold jetNorm
  refine le_csSup ⟨M,?_⟩ (mem_range_self x)
  rintro _ ⟨y,rfl⟩
  exact p.bounded _ hj y

theorem Prior.pos (p : Prior f M) (hj : j ≤ 4) : 0 ≤ jetNorm f j :=
  (norm_nonneg _).trans (p.point hj 0)

theorem jetNorm_le {R : ℝ} (hb : ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ R) :
    jetNorm f j ≤ R := by
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨x,rfl⟩
  exact hb x

theorem Prior.lip (p : Prior f M) (hj : j < 4) (x y : Plane) :
    ‖iteratedFDeriv ℝ j f x-iteratedFDeriv ℝ j f y‖ ≤ jetNorm f (j+1)*‖x-y‖ := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ j f) :=
    p.smooth.differentiable_iteratedFDeriv (by exact_mod_cast hj)
  apply (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) _ (mem_univ y) (mem_univ x)
  intro z _
  rw [norm_fderiv_iteratedFDeriv]
  exact p.point hj z

theorem Prior.shift (p : Prior f M) (hj : j < 4) {D : ℝ} (hd : 0 ≤ D)
    (hb : ∀ x y, ‖iteratedFDeriv ℝ (j+1) f x - iteratedFDeriv ℝ (j+1) f y‖ ≤ D*‖x-y‖)
    {t : ℝ} (ht : 0 < t) :
    jetNorm f (j+1) ≤ D*t+2*jetNorm f j/t := by
  have hf : Differentiable ℝ (iteratedFDeriv ℝ j f) :=
    p.smooth.differentiable_iteratedFDeriv (by exact_mod_cast hj)
  apply jetNorm_le
  intro x
  rw [← norm_fderiv_iteratedFDeriv]
  refine interpolation hf hd (p.pos hj.le) ht ?_ (p.point hj.le) x
  intro u v
  have he := hb u v
  rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,Function.comp_apply,
    ← dist_eq_norm,LinearIsometryEquiv.dist_map,dist_eq_norm] at he
  exact he

theorem Prior.low (p : Prior f M) (x y : Plane) :
    ‖f x-f y‖ ≤ jetNorm f 1*‖x-y‖ := by
  have hd := p.smooth.differentiable (by norm_num)
  apply (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) _ (mem_univ y) (mem_univ x)
  intro z _
  rw [← norm_iteratedFDeriv_one]
  exact p.point (by decide) z

theorem Prior.next (p : Prior f M) (x y : Plane) :
    ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ jetNorm f 2*‖x-y‖ := by
  have h₁ : ContDiff ℝ 1 (fderiv ℝ f) := p.smooth.fderiv_right (by norm_num)
  have hd := h₁.differentiable one_ne_zero
  apply (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) _ (mem_univ y) (mem_univ x)
  intro z _
  rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
  exact p.point (by decide) z

end Helmholtz.Simple.Upper.HalfOrder.Scales
end
