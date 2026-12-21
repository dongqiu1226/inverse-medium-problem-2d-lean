import HourCDivision

/-!
Actual complex one-variable jets at a vertical momentum. These two
rules include the conversion between real differentiation and complex
pointwise multiplication. They are used below to instantiate Chart.
-/
noncomputable section
open Filter
open scoped ContDiff Topology
namespace Helmholtz.Instability.RealWindow.Symbol

theorem constant_jet (b : ℂ) {g : ℝ → ℂ} {η : ℝ} (j : ℕ) (hg : ContDiffAt ℝ j g η) :
    iteratedDeriv j (fun t => b*g t) η = b*iteratedDeriv j g η := by
  induction j generalizing g with
  | zero => simp
  | succ j ih =>
    have h : deriv (fun t => b*g t) =ᶠ[𝓝 η] fun t => b * deriv g t := by
      filter_upwards [hg.eventually (by simp)] with t ht
      exact ((ht.differentiableAt (by simp)).hasDerivAt.const_mul b).deriv
    rw [iteratedDeriv_succ',h.iteratedDeriv_eq j,iteratedDeriv_succ']
    exact ih (hg.derivWithin (by simp))

theorem affine_jet (b e : ℝ) {g : ℝ → ℂ} {η : ℝ} (j : ℕ) (hg : ContDiffAt ℝ j g η) :
    iteratedDeriv j (fun t => ((b*t+e:ℝ):ℂ)*g t) η =
    ((b*η+e:ℝ):ℂ)*iteratedDeriv j g η + ((b*j:ℝ):ℂ)*iteratedDeriv (j-1) g η := by
  induction j generalizing g with
  | zero => simp
  | succ j ih =>
    let f := fun t => ((b*t+e:ℝ):ℂ)
    have hf (t : ℝ) : HasDerivAt f (b:ℂ) t := by
      simpa only [mul_one] using!
        ((((hasDerivAt_id' t).const_mul b).add_const e).ofReal_comp)
    have h : deriv (fun t => ((b*t+e:ℝ):ℂ)*g t) =ᶠ[𝓝 η]
        (fun t => (b:ℂ)*g t) + (fun t => ((b*t+e:ℝ):ℂ)*deriv g t) := by
      filter_upwards [hg.eventually (by simp)] with t ht
      exact ((hf t).mul (ht.differentiableAt (by simp)).hasDerivAt).deriv
    have hg' : ContDiffAt ℝ j (deriv g) η := hg.derivWithin (by simp)
    have hg₀ : ContDiffAt ℝ j g η := hg.of_le (by exact_mod_cast Nat.le_succ j)
    have h₁ : ContDiffAt ℝ j (fun t => (b:ℂ)*g t) η := contDiffAt_const.mul hg₀
    have h₂ : ContDiffAt ℝ j (fun t => ((b*t+e:ℝ):ℂ)*deriv g t) η :=
      (show ContDiffAt ℝ j f η from Complex.ofRealCLM.contDiff.contDiffAt.comp η (show ContDiffAt ℝ j (fun t : ℝ => b*t+e) η by fun_prop)).mul hg'
    rw [iteratedDeriv_succ',h.iteratedDeriv_eq j,iteratedDeriv_add h₁ h₂,
      constant_jet _ j hg₀,ih hg',iteratedDeriv_succ',Nat.add_sub_cancel]
    cases j with
    | zero => simp [add_comm]
    | succ j =>
      rw [Nat.add_sub_cancel,← iteratedDeriv_succ' (n := j) (f := g)]
      push_cast
      ring

#print axioms constant_jet
#print axioms affine_jet
end Helmholtz.Instability.RealWindow.Symbol
end
