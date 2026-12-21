import MorseChart

/-!
Lemma 5.6, finite-interval quadratic phase. Classification C.
The divided differences are actual averages. No assertion about the
improper Fresnel integral is included in the hypotheses.
-/
noncomputable section
namespace Helmholtz.Simple.FiniteMorse
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

def op (j : ℕ) (h : ℝ → ℝ) := avg (fun t => t^j) h

theorem op_cont {R : ℝ} (j : ℕ) {h : ℝ → ℝ} (hc : ContinuousOn h (zone R)) :
    ContinuousOn (op j h) (zone R) := avg_cont (continuous_id.pow j) hc

theorem op_diff {R : ℝ} (j : ℕ) {h k : ℝ → ℝ}
    (hh : ∀ y ∈ zone R, HasDerivAt h (k y) y) (hk : ContinuousOn k (zone R))
    {x : ℝ} (hx : x ∈ zone R) :
    HasDerivAt (op j h) (op (j+1) k x) x := by
  have hc : ContinuousOn h (zone R) := fun y hy =>
    (hh y hy).continuousAt.continuousWithinAt
  simpa only [op,pow_succ] using! avg_diff (continuous_id.pow j) hc hk hh hx

theorem op_split {R : ℝ} {f h : ℝ → ℝ}
    (hf : ∀ y ∈ zone R, HasDerivAt f (h y) y) (hc : ContinuousOn h (zone R))
    {x : ℝ} (hx : x ∈ zone R) : f x = f 0 + x * op 0 h x := by
  have hh : ∀ y ∈ zone R, HasDerivAt (fun u => f u - f 0) (h y) y :=
    fun y hy => (hf y hy).sub_const _
  have he := first_difference (show f 0 - f 0 = 0 by ring) hh hc hx
  have hz : op 0 h = mean h := by simp [op,mean]
  rw [hz]
  linarith

theorem op_one_center (h : ℝ → ℝ) : op 1 h 0 = h 0/2 := by
  rw [op,avg_interval]
  simp only [mul_zero,pow_one,intervalIntegral.integral_mul_const,integral_id]
  ring

theorem op_bound {R M : ℝ} (j : ℕ) {h : ℝ → ℝ}
    (hc : ContinuousOn h (zone R)) (hb : ∀ x ∈ zone R, |h x| ≤ M)
    {x : ℝ} (hx : x ∈ zone R) : |op j h x| ≤ M := by
  have hi : IntervalIntegrable (fun t => t^j * h (t*x)) volume (0:ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (avg_integrable (continuous_id.pow j) hc hx)
  have hm (t : ℝ) (ht : t ∈ unitSeg) : |t^j * h (t*x)| ≤ M := by
    rw [abs_mul,abs_pow,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans
      (hb _ (inside hx ht))
  rw [op,avg_interval]
  apply abs_le.mpr
  constructor
  · have hi₀ : IntervalIntegrable (fun _ : ℝ => -M) volume 0 1 := intervalIntegrable_const
    simpa using intervalIntegral.integral_mono_on zero_le_one hi₀ hi
      (fun t ht => (abs_le.mp (hm t ht)).1)
  · have hi₀ : IntervalIntegrable (fun _ : ℝ => M) volume 0 1 := intervalIntegrable_const
    simpa using intervalIntegral.integral_mono_on zero_le_one hi hi₀
      (fun t ht => (abs_le.mp (hm t ht)).2)

def rate (κ : ℝ) : ℂ := (κ:ℂ)*Complex.I
def quad (κ x : ℝ) := Complex.exp ((rate κ / 2) * (x:ℂ)^2)
def osc (κ a b : ℝ) (f : ℝ → ℝ) := ∫ x in a..b, quad κ x * (f x : ℂ)
def fresnel (κ a b : ℝ) := ∫ x in a..b, quad κ x
def edge (κ a b : ℝ) (f : ℝ → ℝ) :=
  quad κ b * (f b : ℂ) - quad κ a * (f a : ℂ)

theorem norm_quad (κ x : ℝ) : ‖quad κ x‖ = 1 := by
  have he : (rate κ / 2) * (x:ℂ)^2 = (((κ*x^2/2 : ℝ) : ℂ) * Complex.I) := by
    unfold rate
    push_cast
    ring
  rw [quad,he,Complex.norm_exp_ofReal_mul_I]

theorem quad_diff (κ x : ℝ) : HasDerivAt (quad κ) (rate κ * (x:ℂ) * quad κ x) x := by
  have hi : HasDerivAt (fun y : ℝ => (y:ℂ)) (1:ℂ) x := by
    simpa using! (Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt
  let g := fun y : ℝ => (rate κ/2)*(y:ℂ)^2
  have hg : HasDerivAt g (rate κ * (x:ℂ)) x := by
    have hh := (hi.pow 2).const_mul (rate κ/2)
    unfold g
    refine hh.congr_deriv ?_
    norm_num
    <;> ring
  refine hg.cexp.congr_deriv ?_
  simp [g,quad,mul_comm]

theorem quad_cont (κ : ℝ) : Continuous (quad κ) :=
  continuous_iff_continuousAt.mpr (fun x => (quad_diff κ x).continuousAt)

theorem osc_integrable {a b R : ℝ} (hab : a ≤ b) (hs : Icc a b ⊆ zone R)
    (κ : ℝ) {f : ℝ → ℝ} (hc : ContinuousOn f (zone R)) :
    IntervalIntegrable (fun x => quad κ x * (f x : ℂ)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (quad_cont κ).continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
    (hc.mono hs))

/-- One integration by parts. The formula holds at κ=0 as well, since
no reciprocal is taken here. The endpoint correction is retained. -/
theorem quadratic_parts {a b R : ℝ} (hab : a ≤ b) (hs : Icc a b ⊆ zone R)
    (κ : ℝ) {f d h : ℝ → ℝ}
    (hf : ContinuousOn f (zone R)) (hc : ContinuousOn h (zone R))
    (hd : ∀ x ∈ zone R, HasDerivAt d (h x) x)
    (hsplit : ∀ x ∈ zone R, f x = f 0 + x*d x) :
    rate κ * (osc κ a b f - (f 0 : ℂ)*fresnel κ a b) =
      edge κ a b d - osc κ a b h := by
  let L := fun x : ℝ => quad κ x * (d x : ℂ)
  let G := fun x : ℝ => rate κ * (quad κ x * (f x : ℂ) - (f 0 : ℂ)*quad κ x)
    + quad κ x * (h x : ℂ)
  have hder (x : ℝ) (hx : x ∈ zone R) : HasDerivAt L (G x) x := by
    have hd' := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hd x hx)
    have H := (quad_diff κ x).mul hd'
    unfold L G
    refine H.congr_deriv ?_
    rw [hsplit x hx]
    simp only [Function.comp_apply,Complex.ofRealCLM_apply,Complex.ofReal_add,Complex.ofReal_mul]
    ring
  have hf' := osc_integrable hab hs κ hf
  have hh' := osc_integrable hab hs κ hc
  have hi := ((quad_cont κ).intervalIntegrable (μ := volume) a b).const_mul (f 0 : ℂ)
  have hG : IntervalIntegrable G volume a b := ((hf'.sub hi).const_mul (rate κ)).add hh'
  have he : (∫ x in a..b, G x) = L b - L a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hG
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact hder x (hs hx)
  unfold G at he
  rw [intervalIntegral.integral_add ((hf'.sub hi).const_mul (rate κ)) hh',
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hf' hi,
    intervalIntegral.integral_const_mul] at he
  exact eq_sub_of_add_eq he

theorem uniform_osc_bound {a b R M : ℝ} (hab : a ≤ b) (hs : Icc a b ⊆ zone R)
    (κ : ℝ) {h : ℝ → ℝ} (hc : ContinuousOn h (zone R))
    (hb : ∀ x ∈ zone R, |h x| ≤ M) : ‖osc κ a b h‖ ≤ (b-a)*M := by
  unfold osc
  calc
    _ ≤ ∫ x in a..b, ‖quad κ x * (h x : ℂ)‖ := by
      simp only [intervalIntegral.integral_of_le hab]
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ _ in a..b, M := by
      refine intervalIntegral.integral_mono_on hab (osc_integrable hab hs κ hc).norm
        intervalIntegrable_const ?_
      intro x hx
      rw [norm_mul,norm_quad,one_mul,Complex.norm_real,Real.norm_eq_abs]
      exact hb _ (hs hx)
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]

#print axioms op_cont
#print axioms op_diff
#print axioms op_split
#print axioms op_one_center
#print axioms op_bound
#print axioms norm_quad
#print axioms quad_diff
#print axioms quad_cont
#print axioms osc_integrable
#print axioms quadratic_parts
#print axioms uniform_osc_bound
end Helmholtz.Simple.FiniteMorse
end
