import GeBivariate

/-!
Appendix B.2, lines 2951–2967. Classification C.
The two real variables are restricted to germs at u=0 and α=θ.
On the first axis the pullback is the ordinary normalized Taylor
polynomial. On the second axis it is a formal angular substitution.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def inU (f : ℝ → ℂ) : Two := fun u _ => f u
def inAngle (f : ℝ → ℂ) : Two := fun _ z => f z
def param : Two := inU fun u => u

theorem pull_congr (J : ℕ) (p : P) {θ : ℝ} {f g : Two}
    (he : ∀ᶠ u in 𝓝 (0:ℝ), f u =ᶠ[𝓝 θ] g u) :
    pull J p θ f = pull J p θ g := by
  unfold pull
  apply mixed_congr
  intro i n _
  apply nc_congr
  filter_upwards [he] with u hu
  exact nc_congr hu n

theorem smooth_inU {J : ℕ} (θ : ℝ) {f : ℝ → ℂ} (hf : SmoothAt J f 0) :
    smoothTwo J θ (inU f) := by
  refine ⟨Filter.Eventually.of_forall (fun u => smooth_const _ _ _),?_⟩
  intro n hn
  by_cases h : n = 0
  · subst n
    have he : row θ (inU f) 0 = f := funext fun u => nc_zero (inU f u) θ
    rw [he]
    exact hf
  · have he : row θ (inU f) n = fun _ => 0 := by
      funext u
      change nc (fun _ => f u) θ n = 0
      simp [nc_const,h]
    rw [he]
    exact smooth_const _ _ _

theorem smooth_inAngle {J : ℕ} {θ : ℝ} {f : ℝ → ℂ} (hf : SmoothAt J f θ) :
    smoothTwo J θ (inAngle f) :=
  ⟨Filter.Eventually.of_forall (fun _ => hf),fun n _ => smooth_const _ _ (nc f θ n)⟩

theorem pull_inU (J : ℕ) (p : P) (θ : ℝ) (f : ℝ → ℂ) :
    pull J p θ (inU f) = package J (nc f 0) := by
  unfold pull
  rw [← mixed_const J p (nc f 0)]
  apply mixed_congr
  intro i n _
  by_cases h : n = 0
  · have he : row θ (inU f) 0 = f := funext fun u => nc_zero (inU f u) θ
    simp [data,h,he]
  · have he : row θ (inU f) n = fun _ => 0 := by
      funext u
      change nc (fun _ => f u) θ n = 0
      simp [nc_const,h]
    simp [data,he,nc_const,h]

theorem pull_inAngle (J : ℕ) (p : P) (θ : ℝ) (f : ℝ → ℂ) :
    pull J p θ (inAngle f) = scalar J p (nc f θ) := by
  unfold pull mixed tower
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · have he : data θ (inAngle f) 0 = nc f θ :=
      funext fun n => nc_zero (row θ (inAngle f) n) 0
    simp [he]
  · intro i _ hi
    have he : data θ (inAngle f) i = fun _ => 0 := by
      funext n
      change nc (fun _ => nc f θ n) 0 i = 0
      simp [nc_const,hi]
    dsimp only
    rw [he,scalar_zero,mul_zero]

theorem pull_base (J : ℕ) {p : P} (hp : Vanish 1 p) (θ : ℝ) (f : Two) :
    (pull J p θ f).coeff 0 = f 0 θ := by
  rw [pull,mixed_base J hp]
  simp [data,row,nc_zero]

theorem pull_one (J : ℕ) {p : P} (hp : Vanish 1 p) (θ : ℝ) :
    pull J p θ (fun _ _ => 1) = 1 := by
  have he := pull_inAngle J p θ (fun _ => 1)
  have h : nc (fun _ => 1) θ = fun i => if i = 0 then 1 else 0 := funext (nc_const 1 θ)
  rw [h,scalar_const,map_one] at he
  exact he

theorem pull_zero (J : ℕ) (p : P) (θ : ℝ) :
    pull J p θ (fun _ _ => 0) = 0 := by
  have he := pull_inAngle J p θ (fun _ => 0)
  have h : nc (fun _ => 0) θ = fun i => if i = 0 then 0 else 0 := funext (nc_const 0 θ)
  rw [h,scalar_const,map_zero] at he
  exact he

theorem pull_param (J : ℕ) (p : P) (θ : ℝ) :
    Match J (pull J p θ param) X := by
  let f := fun t : ℝ => (t:ℂ)
  have hd (t : ℝ) : HasDerivAt f 1 t := by
    simpa [f,Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)
  have hf : deriv f = fun _ => (1:ℂ) := funext fun t => (hd t).deriv
  intro i hi
  change (pull J p θ (inU f)).coeff i = _
  rw [pull_inU,coeff_package _ _ hi]
  cases i with
  | zero => simp [nc_zero,f]
  | succ i =>
    have he := coeff_of_derivative f 0 i
    rw [hf,nc_const] at he
    apply mul_left_cancel₀ (step_ne i)
    rw [← he]
    by_cases h : i = 0
    · simp [h]
    · simp [h,coeff_X]

theorem param_pow (J : ℕ) (θ : ℝ) (i : ℕ) :
    smoothTwo J θ (fun u _ => (u:ℂ)^i) :=
  smooth_inU θ ((smooth_linear J 0).pow i)

theorem pull_param_pow (J : ℕ) {p : P} (hp : Vanish 1 p) (θ : ℝ) (i : ℕ) :
    Match J (pull J p θ (fun u _ => (u:ℂ)^i)) (X^i) := by
  induction i with
  | zero => simp only [pow_zero,pull_one J hp]; exact Match.refl _ _
  | succ i ih =>
    simp only [pow_succ]
    have h := pull_mul hp (param_pow J θ i) (smooth_inU θ (smooth_linear J 0))
    exact h.trans (ih.mul (pull_param J p θ))

#print axioms pull_congr
#print axioms smooth_inU
#print axioms smooth_inAngle
#print axioms pull_inU
#print axioms pull_inAngle
#print axioms pull_base
#print axioms pull_one
#print axioms pull_zero
#print axioms pull_param
#print axioms param_pow
#print axioms pull_param_pow
end Helmholtz.Concentration.BTwo.Ge
end
