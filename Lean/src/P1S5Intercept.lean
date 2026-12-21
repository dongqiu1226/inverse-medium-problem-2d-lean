import P1S5SliceLine
import Helmholtz.P1S5Vanishing

/-!
Class C. Lemma 5.9, source/main.tex 3131–3142.
The cone excludes the same sign on every translated line, including
all required derivatives in the intercept and all integrable moments.
-/
noncomputable section
namespace Helmholtz.P1S5Slice
open Helmholtz.Concentration Helmholtz.P1S5Cone MeasureTheory Real Filter Set
open scoped Topology
set_option maxHeartbeats 1500000

variable {G : Plane → ℂ} {c s v : ℝ} {D k : ℕ}

theorem orth_row (hg : ConeDecay G c D) (hc : 0 < c) (he : Exterior c s v)
    (hd : 4 ≤ D) (hk : k < D) (y : ℝ) : Orth s (row G v k y) := by
  induction k generalizing y with
  | zero =>
    have heq : row G v 0 y = fun x => G (line v y x) := by
      funext x
      simp [row,test]
    rw [heq]
    exact orth_line hg hc he hd y
  | succ k ih =>
    intro ν hn
    obtain ⟨B,hB,hr⟩ := hg.2.2
    have ht : Continuous (osc (s*ν)) := by unfold osc; fun_prop
    let F := fun t x => osc (s*ν) x * row G v k t x
    let H := fun t x => osc (s*ν) x * row G v (k+1) t x
    apply vanishing_derivative (F:=F) (H:=H) (y:=y)
      (fun t => mod_int ((row_decay hg (by omega : k < D) v t).int (by omega)) _)
      (ht.mul (row_cont hg.2.1 hk v y)) ?_
      (integrable_inv_one_add_sq.const_mul (B*2^(k+1)))
      (fun x t => (row_deriv hg.2.1 (by omega : k < D) v t x).const_mul _)
      (Eventually.of_forall fun t => ih (by omega) t ν hn)
    intro x t
    unfold H
    rw [norm_mul,norm_osc,one_mul]
    exact (row_bound hr hB.le hk.le v t x).trans
      (mul_le_mul_of_nonneg_left (simple_kernel (by omega : 2 ≤ D) x) (by positivity))

theorem Orth.moment_mul {f : ℝ → ℂ} (ho : Orth s f) (hs : s ≠ 0)
    (hf : Continuous f) (hi : Integrable f) (hm : Integrable (moment f)) :
    Orth s (moment f) := by
  intro ν hn
  let F := fun t x => osc (s*t) x*f x
  let H := fun t x => Complex.I*(s:ℂ)*(osc (s*t) x*moment f x)
  have hz : (∫ x, H ν x) = 0 := by
    apply vanishing_derivative (F:=F) (H:=H)
      (fun t => mod_int hi _) (by unfold H osc moment; fun_prop) ?_
      (hm.norm.const_mul ‖Complex.I*(s:ℂ)‖) ?_ ?_
    · intro x t
      unfold H
      simp only [norm_mul,norm_osc,one_mul,le_refl]
    · intro x t
      unfold H moment
      simp only [← mul_assoc]
      exact (osc_deriv s t x).mul_const (f x) |>.congr_deriv (by ring)
    filter_upwards [Ioi_mem_nhds hn] with t ht
    exact ho t ht
  unfold H at hz
  rw [integral_const_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr hs))

#print axioms orth_row
#print axioms Orth.moment_mul
end Helmholtz.P1S5Slice
end
