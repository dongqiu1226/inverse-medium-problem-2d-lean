import GeLeibniz

/-!
Appendix B.2, lines 2952–2967. Classification A/C.
Local finite differentiability of a scalar Taylor jet. The neighborhoods
are allowed to depend on the time point and on the two endpoints.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

variable {J : ℕ} {x : ℝ} {f g : ℝ → ℂ}

theorem SmoothAt.near (hf : SmoothAt J f x) : ∀ᶠ y in 𝓝 x, SmoothAt J f y :=
  eventually_eventually_nhds.mpr hf

theorem SmoothAt.coeff (hf : SmoothAt J f x) {i : ℕ} (hi : i < J) :
    DifferentiableAt ℝ (fun y => nc f y i) x :=
  (nc_derivative (Filter.Eventually.self_of_nhds hf i hi)).differentiableAt

theorem SmoothAt.congr (hf : SmoothAt J f x) (h : g =ᶠ[𝓝 x] f) :
    SmoothAt J g x := by
  apply smooth_of_nc
  filter_upwards [hf.near,eventually_eventually_nhds.mpr h] with y hy he
  intro i hi
  apply (hy.coeff hi).congr_of_eventuallyEq
  filter_upwards [eventually_eventually_nhds.mpr he] with t ht
  exact nc_congr ht i

theorem SmoothAt.add (hf : SmoothAt J f x) (hg : SmoothAt J g x) :
    SmoothAt J (fun t => f t + g t) x := by
  apply smooth_of_nc
  filter_upwards [hf.near,hg.near] with y hy hz
  intro i hi
  apply ((hy.coeff hi).add (hz.coeff hi)).congr_of_eventuallyEq
  filter_upwards [hy.near,hz.near] with t ht hs
  exact nc_add ht hs hi.le

theorem SmoothAt.sub (hf : SmoothAt J f x) (hg : SmoothAt J g x) :
    SmoothAt J (fun t => f t - g t) x := by
  apply smooth_of_nc
  filter_upwards [hf.near,hg.near] with y hy hz
  intro i hi
  apply ((hy.coeff hi).sub (hz.coeff hi)).congr_of_eventuallyEq
  filter_upwards [hy.near,hz.near] with t ht hs
  exact nc_sub ht hs hi.le

theorem smooth_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, SmoothAt J (F i) x) :
    SmoothAt J (fun t => ∑ i ∈ s, F i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using smooth_const J x 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem finite_diff {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    DifferentiableAt ℝ (fun t => ∑ i ∈ s, F i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem SmoothAt.mul (hf : SmoothAt J f x) (hg : SmoothAt J g x) :
    SmoothAt J (fun t => f t * g t) x := by
  apply smooth_of_nc
  filter_upwards [hf.near,hg.near] with y hy hz
  intro i hi
  have hd : DifferentiableAt ℝ
      (fun t => ∑ k ∈ Finset.range (i+1), nc f t k * nc g t (i-k)) y := by
    apply finite_diff _ (F := fun k t => nc f t k * nc g t (i-k))
    intro k hk
    have h := Finset.mem_range.mp hk
    exact (hy.coeff (by omega : k < J)).mul (hz.coeff (by omega : i-k < J))
  apply hd.congr_of_eventuallyEq
  filter_upwards [hy.near,hz.near] with t ht hs
  exact nc_mul ht hs hi.le

theorem SmoothAt.pow (hf : SmoothAt J f x) (n : ℕ) :
    SmoothAt J (fun t => f t ^ n) x := by
  induction n with
  | zero => simp only [pow_zero]; exact smooth_const J x 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem SmoothAt.derivative (hf : SmoothAt (J+1) f x) :
    SmoothAt J (deriv f) x := by
  filter_upwards [hf] with y hy
  intro i hi
  rw [← iteratedDeriv_one,shifted_iterate]
  exact hy (i+1) (by omega)

theorem smooth_linear (J : ℕ) (x : ℝ) : SmoothAt J (fun y : ℝ => (y:ℂ)) x := by
  let u := fun y : ℝ => (y:ℂ)
  have hd (y : ℝ) : HasDerivAt u 1 y := by
    simpa [u,Function.comp_def] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id' y)
  have hu : deriv u = fun _ => 1 := funext fun y => (hd y).deriv
  filter_upwards with y
  intro i _
  cases i with
  | zero => simpa using (hd y).differentiableAt
  | succ i =>
    change DifferentiableAt ℝ (iteratedDeriv (i+1) u) y
    rw [← shifted_iterate u i 1,iteratedDeriv_one,hu]
    exact Filter.Eventually.self_of_nhds (smooth_const (i+1) y 1) i (by omega)

#print axioms SmoothAt.near
#print axioms SmoothAt.coeff
#print axioms SmoothAt.congr
#print axioms SmoothAt.add
#print axioms SmoothAt.sub
#print axioms smooth_sum
#print axioms finite_diff
#print axioms SmoothAt.mul
#print axioms SmoothAt.pow
#print axioms SmoothAt.derivative
#print axioms smooth_linear
end Helmholtz.Concentration.BTwo.Ge
end
