import GeTaylor

/-!
Appendix B.2, lines 2952–2987. Classification A/C.
The normalized Leibniz rule needed for angular and metric derivatives.
The coefficient formulas involve only finite sums.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

theorem cauchy_next (a b : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1),
      ((((i+1:ℕ):ℂ)*a (i+1))*b (n-i) + a i*(((n-i+1:ℕ):ℂ)*b (n-i+1)))) =
    ((n+1:ℕ):ℂ)*(∑ i ∈ Finset.range (n+1+1),a i*b (n+1-i)) := by
  let f := fun i : ℕ => (i:ℂ)*a i*b (n+1-i)
  let g := fun i : ℕ => a i*((((n+1-i:ℕ):ℂ))*b (n+1-i))
  have h₁ : (∑ i ∈ Finset.range (n+1), (((i+1:ℕ):ℂ)*a (i+1))*b (n-i)) =
      ∑ i ∈ Finset.range (n+1+1), f i := by
    rw [Finset.sum_range_succ' f (n+1)]
    simp [f,Nat.succ_sub_succ_eq_sub]
  have h₂ : (∑ i ∈ Finset.range (n+1), a i*(((n-i+1:ℕ):ℂ)*b (n-i+1))) =
      ∑ i ∈ Finset.range (n+1+1), g i := by
    rw [Finset.sum_range_succ _ (n+1),show g (n+1) = 0 by simp [g],add_zero]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have h := Finset.mem_range.mp hi
    unfold g
    rw [show n+1-i = n-i+1 by omega]
  rw [Finset.sum_add_distrib,h₁,h₂,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h := Finset.mem_range.mp hi
  unfold f g
  rw [Nat.cast_sub (show i ≤ n+1 by omega)]
  ring

theorem nc_mul {J : ℕ} {f g : ℝ → ℂ} {x : ℝ}
    (hf : SmoothAt J f x) (hg : SmoothAt J g x) {n : ℕ} (hn : n ≤ J) :
    nc (fun y => f y*g y) x n =
      ∑ i ∈ Finset.range (n+1), nc f x i * nc g x (n-i) := by
  let A := fun k y => ∑ i ∈ Finset.range (k+1), nc f y i * nc g y (k-i)
  refine realize (J := J) A ?_ ?_ n hn
  · simp [A,nc_zero]
  · filter_upwards [hf,hg] with y hy hz
    intro k hk
    unfold A
    rw [← cauchy_next (nc f y) (nc g y) k]
    apply HasDerivAt.fun_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact (nc_derivative (hy i (by omega))).mul (nc_derivative (hz (k-i) (by omega)))

theorem nc_factor (c : ℂ) (f : ℝ → ℂ) (x : ℝ) {J n : ℕ} (hf : SmoothAt J f x) (hn : n ≤ J) :
    nc (fun y => c*f y) x n = c*nc f x n := by
  refine realize (J := J) (fun k y => c*nc f y k) ?_ ?_ n hn
  · simp [nc_zero]
  · filter_upwards [hf] with y hy
    intro k hk
    rw [mul_left_comm]
    exact (nc_derivative (hy k hk)).const_mul c

theorem shifted_iterate (f : ℝ → ℂ) (n d : ℕ) :
    iteratedDeriv n (iteratedDeriv d f) = iteratedDeriv (n+d) f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,show n+1+d=n+d+1 by omega,iteratedDeriv_succ]

theorem coeff_of_derivative (f : ℝ → ℂ) (x : ℝ) (n : ℕ) :
    nc (deriv f) x n = ((n+1:ℕ):ℂ)*nc f x (n+1) := by
  rw [nc_step,nc,← iteratedDeriv_one,shifted_iterate,iteratedDeriv_succ]

theorem smooth_const (J : ℕ) (x : ℝ) (c : ℂ) : SmoothAt J (fun _ => c) x := by
  have hc (n : ℕ) : iteratedDeriv n (fun _ : ℝ => c) =
      (fun _ => if n = 0 then c else 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ,ih]
      simp
  filter_upwards with y
  intro i _
  rw [hc]
  exact differentiableAt_const _

theorem smooth_of_nc {J : ℕ} {x : ℝ} {f : ℝ → ℂ}
    (h : ∀ᶠ y in 𝓝 x, ∀ n < J, DifferentiableAt ℝ (fun t => nc f t n) y) :
    SmoothAt J f x := by
  filter_upwards [h] with y hy
  intro n hn
  have he : iteratedDeriv n f = fun t => nc f t n * (n.factorial:ℂ) :=
    funext fun _ => (div_mul_cancel₀ _ (fact_ne n)).symm
  rw [he]
  exact (hy n hn).mul_const _

#print axioms cauchy_next
#print axioms nc_mul
#print axioms nc_factor
#print axioms shifted_iterate
#print axioms coeff_of_derivative
#print axioms smooth_const
#print axioms smooth_of_nc
end Helmholtz.Concentration.BTwo.Ge
end
