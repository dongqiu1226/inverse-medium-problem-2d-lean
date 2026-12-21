import GeMixed

/-!
Appendix B.2, lines 2952–2987. Classification A/C.
One-variable normalized derivatives for complex-valued functions of a
real argument. Leibniz is proved by differentiation and a finite
reindexing, without an analyticity assumption.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def nc (f : ℝ → ℂ) (x : ℝ) (n : ℕ) := iteratedDeriv n f x / (n.factorial : ℂ)

def SmoothAt (J : ℕ) (f : ℝ → ℂ) (x : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ n < J, DifferentiableAt ℝ (iteratedDeriv n f) y

theorem fact_ne (n : ℕ) : (n.factorial : ℂ) ≠ 0 := by
  exact_mod_cast Nat.factorial_ne_zero n

theorem step_ne (n : ℕ) : ((n+1:ℕ) : ℂ) ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero n

theorem nc_zero (f : ℝ → ℂ) (x : ℝ) : nc f x 0 = f x := by simp [nc]

theorem nc_one (f : ℝ → ℂ) (x : ℝ) : nc f x 1 = deriv f x := by
  simp [nc,iteratedDeriv_one]

theorem nc_step (f : ℝ → ℂ) (x : ℝ) (n : ℕ) :
    ((n+1:ℕ):ℂ)*nc f x (n+1) = deriv (iteratedDeriv n f) x / (n.factorial : ℂ) := by
  rw [nc,iteratedDeriv_succ,Nat.factorial_succ,Nat.cast_mul]
  field_simp [fact_ne n,step_ne n]

theorem nc_derivative {f : ℝ → ℂ} {x : ℝ} {n : ℕ}
    (hf : DifferentiableAt ℝ (iteratedDeriv n f) x) :
    HasDerivAt (fun y => nc f y n) (((n+1:ℕ):ℂ) * nc f x (n+1)) x := by
  rw [nc_step]
  exact hf.hasDerivAt.div_const _

theorem nc_successor {f : ℝ → ℂ} {x : ℝ} {n : ℕ} {v : ℂ}
    (h : HasDerivAt (fun y => nc f y n) (((n+1:ℕ):ℂ)*v) x) :
    nc f x (n+1) = v := by
  have hd : HasDerivAt (iteratedDeriv n f)
      (((n+1:ℕ):ℂ)*v*(n.factorial:ℂ)) x := by
    have he : (fun y => nc f y n * (n.factorial:ℂ)) = iteratedDeriv n f := by
      funext y
      exact div_mul_cancel₀ _ (fact_ne n)
    rw [← he]
    exact h.mul_const _
  apply mul_left_cancel₀ (step_ne n)
  rw [nc_step,hd.deriv,mul_div_cancel_right₀ _ (fact_ne n)]

theorem realize {J : ℕ} {x : ℝ} {f : ℝ → ℂ} (A : ℕ → ℝ → ℂ)
    (h₀ : A 0 =ᶠ[𝓝 x] f)
    (hd : ∀ᶠ y in 𝓝 x, ∀ n < J,
      HasDerivAt (A n) (((n+1:ℕ):ℂ) * A (n+1) y) y) :
    ∀ n ≤ J, nc f x n = A n x := by
  suffices h : ∀ n ≤ J, (fun y => nc f y n) =ᶠ[𝓝 x] A n from
    fun n hn => (h n hn).eq_of_nhds
  intro n hn
  induction n with
  | zero => simpa only [nc_zero] using h₀.symm
  | succ n ih =>
    have he := ih (by omega)
    filter_upwards [hd,eventually_eventually_nhds.mpr he] with y hy he'
    exact nc_successor ((hy n hn).congr_of_eventuallyEq he')

theorem nc_congr {f g : ℝ → ℂ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) (n : ℕ) :
    nc f x n = nc g x n := by
  have he : iteratedDeriv n f =ᶠ[𝓝 x] iteratedDeriv n g := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      simp only [iteratedDeriv_succ]
      filter_upwards [eventually_eventually_nhds.mpr ih] with y hy
      exact Filter.EventuallyEq.deriv_eq hy
  rw [nc,nc,he.eq_of_nhds]

theorem nc_const (c : ℂ) (x : ℝ) (n : ℕ) :
    nc (fun _ => c) x n = if n = 0 then c else 0 := by
  have hd (j : ℕ) : iteratedDeriv (j+1) (fun _ : ℝ => c) = 0 := by
    induction j with
    | zero => funext y; simp [iteratedDeriv_one]
    | succ j ih => rw [iteratedDeriv_succ,ih]; simp
  cases n with
  | zero => simp [nc_zero]
  | succ j => simp [nc,hd j]

theorem SmoothAt.lower {J n : ℕ} {x : ℝ} {f : ℝ → ℂ}
    (h : SmoothAt J f x) (hn : n ≤ J) : SmoothAt n f x := by
  filter_upwards [h] with y hy
  exact fun i hi => hy i (hi.trans_le hn)

theorem nc_add {J : ℕ} {f g : ℝ → ℂ} {x : ℝ}
    (hf : SmoothAt J f x) (hg : SmoothAt J g x) {n : ℕ} (hn : n ≤ J) :
    nc (fun y => f y + g y) x n = nc f x n + nc g x n := by
  refine realize (J := J) (fun i y => nc f y i + nc g y i) ?_ ?_ n hn
  · simp [nc_zero]
  · filter_upwards [hf,hg] with y hy hz
    intro i hi
    rw [mul_add]
    exact (nc_derivative (hy i hi)).add (nc_derivative (hz i hi))

theorem nc_sub {J : ℕ} {f g : ℝ → ℂ} {x : ℝ}
    (hf : SmoothAt J f x) (hg : SmoothAt J g x) {n : ℕ} (hn : n ≤ J) :
    nc (fun y => f y - g y) x n = nc f x n - nc g x n := by
  refine realize (J := J) (fun i y => nc f y i - nc g y i) ?_ ?_ n hn
  · simp [nc_zero]
  · filter_upwards [hf,hg] with y hy hz
    intro i hi
    rw [mul_sub]
    exact (nc_derivative (hy i hi)).sub (nc_derivative (hz i hi))

theorem finite_near {ι : Type*} (s : Finset ι) {x : ℝ} {P : ι → ℝ → Prop}
    (hf : ∀ i ∈ s, ∀ᶠ y in 𝓝 x, P i y) : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, P i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    have he := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    filter_upwards [he,hf a (Finset.mem_insert_self _ _)] with y hy ha
    simpa only [Finset.forall_mem_insert] using And.intro ha hy

theorem nc_sum {J : ℕ} {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℂ} {x : ℝ}
    (hf : ∀ i ∈ s, SmoothAt J (F i) x) {n : ℕ} (hn : n ≤ J) :
    nc (fun y => ∑ i ∈ s, F i y) x n = ∑ i ∈ s, nc (F i) x n := by
  refine realize (J := J) (fun k y => ∑ i ∈ s, nc (F i) y k) ?_ ?_ n hn
  · simp [nc_zero]
  · have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, ∀ k < J, DifferentiableAt ℝ (iteratedDeriv k (F i)) y :=
      finite_near s hf
    filter_upwards [he] with y hy
    intro k hk
    rw [Finset.mul_sum]
    apply HasDerivAt.fun_sum
    intro i hi
    exact nc_derivative (hy i hi k hk)

#print axioms fact_ne
#print axioms step_ne
#print axioms nc_zero
#print axioms nc_one
#print axioms nc_step
#print axioms nc_derivative
#print axioms nc_successor
#print axioms realize
#print axioms nc_congr
#print axioms nc_const
#print axioms SmoothAt.lower
#print axioms nc_add
#print axioms nc_sub
#print axioms finite_near
#print axioms nc_sum
end Helmholtz.Concentration.BTwo.Ge
end
