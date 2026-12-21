import OpticalDerivative

/-!
Lemma 5.4. Classification C. Recursion at order five uses only four
classical derivatives and a Lipschitz bound on the fourth one. The phase
defect is the distance of the actual complex exponential from one.
-/
noncomputable section
namespace Helmholtz.Simple.PhaseLift
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

def diff : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f x
  | k+1, f, x => diff k f (x+1) - diff k f x

theorem diff_deriv {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    (k : ℕ) (t : ℝ) : HasDerivAt (diff k f) (diff k g t) t := by
  induction k generalizing t with
  | zero => exact h t
  | succ k ih =>
    have hd := (ih (t+1)).comp t ((hasDerivAt_id' t).add_const 1)
    have h₁ : HasDerivAt (fun s => diff k f (s+1)) (diff k g (t+1)) t := by
      simpa only [Function.comp_def,mul_one,one_mul] using hd
    exact h₁.sub (ih t)

theorem diff_step {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    {k : ℕ} {B : ℝ} (hb : ∀ s, |diff k g s| ≤ B) (t : ℝ) :
    |diff (k+1) f t| ≤ B := by
  have hd : Differentiable ℝ (diff k f) := fun s => (diff_deriv h k s).differentiableAt
  obtain ⟨s,_,he⟩ := exists_deriv_eq_slope (diff k f) (show t < t+1 by linarith)
    hd.continuous.continuousOn hd.differentiableOn
  rw [(diff_deriv h k s).deriv,add_sub_cancel_left,div_one] at he
  have hbound := hb s
  rw [he] at hbound
  exact hbound

/-- The bound on the fourth derivative is a genuine first difference.
On a line with velocity h it follows from a Lipschitz bound on D⁴
with the factor ‖h‖⁵. -/
def Jet (f : ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ g h j k : ℝ → ℝ, (∀ t, HasDerivAt f (g t) t) ∧
    (∀ t, HasDerivAt g (h t) t) ∧ (∀ t, HasDerivAt h (j t) t) ∧
    (∀ t, HasDerivAt j (k t) t) ∧ (∀ t, |k (t+1) - k t| ≤ B)

theorem fifth {f : ℝ → ℝ} {B : ℝ} (hj : Jet f B) : |diff 5 f 0| ≤ B := by
  obtain ⟨g,h,j,k,h₀,h₁,h₂,h₃,h₄⟩ := hj
  exact diff_step h₀ (k := 4) (diff_step h₁ (k := 3) (diff_step h₂ (k := 2)
    (diff_step h₃ (k := 1) h₄))) 0

def wave (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)
def gap (t : ℝ) := ‖wave t - 1‖

theorem wave_norm (t : ℝ) : ‖wave t‖ = 1 := by simp [wave,Complex.norm_exp]

theorem wave_add (s t : ℝ) : wave (s+t) = wave s * wave t := by
  simp [wave,add_mul,Complex.exp_add]

theorem gap_nonneg (t : ℝ) : 0 ≤ gap t := norm_nonneg _

theorem gap_continuous : Continuous gap := by
  unfold gap wave
  fun_prop

theorem gap_dist (s t : ℝ) : gap (s-t) = ‖wave s - wave t‖ := by
  have h : wave s - wave t = (wave (s-t)-1) * wave t := by
    rw [sub_mul,one_mul,← wave_add,sub_add_cancel]
  rw [h,norm_mul,wave_norm,mul_one]
  rfl

theorem gap_neg (t : ℝ) : gap (-t) = gap t := by
  rw [← zero_sub t,gap_dist,norm_sub_rev]
  simp [gap,wave]

theorem gap_add (s t : ℝ) : gap (s+t) ≤ gap s + gap t := by
  have h : wave (s+t)-1 = (wave s-1)*wave t + (wave t-1) := by rw [wave_add]; ring
  unfold gap
  rw [h]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul,wave_norm,mul_one]

theorem gap_sub (s t : ℝ) : gap (s-t) ≤ gap s + gap t := by
  simpa only [sub_eq_add_neg,gap_neg] using gap_add s (-t)

theorem gap_mul (n : ℕ) (t : ℝ) : gap (n*t) ≤ (n:ℝ)*gap t := by
  induction n with
  | zero => simp [gap,wave]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact (gap_add _ _).trans (by linarith)

theorem gap_sin (x : ℝ) : gap x = 2 * |Real.sin (x/2)| := by
  have h : (gap x)^2 = 4 * Real.sin (x/2)^2 := by
    rw [gap,wave,Complex.sq_norm,Complex.normSq_apply,Complex.exp_mul_I]
    rw [← Complex.ofReal_sin, ← Complex.ofReal_cos]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    have ht : Real.cos x = 1 - 2 * Real.sin (x/2)^2 := by
      have h₂ := Real.cos_two_mul (x/2)
      rw [show 2*(x/2) = x by ring] at h₂
      nlinarith [Real.sin_sq_add_cos_sq (x/2)]
    nlinarith [Real.sin_sq_add_cos_sq x]
  nlinarith [gap_nonneg x,abs_nonneg (Real.sin (x/2)),sq_abs (Real.sin (x/2))]

theorem gap_upper (x : ℝ) : gap x ≤ |x| := by
  rw [gap_sin]
  have h := Real.abs_sin_le_abs (x := x/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith

theorem gap_lower {x : ℝ} (hx : |x| ≤ π) : (2/π) * |x| ≤ gap x := by
  rw [gap_sin]
  have h : (2/π)*(|x|/2) ≤ Real.sin (|x|/2) :=
    Real.mul_le_sin (by positivity) (by linarith)
  have h' : Real.sin (|x|/2) ≤ |Real.sin (x/2)| := by
    rcases le_total 0 x with hp | hn
    · rw [abs_of_nonneg hp]
      exact le_abs_self _
    · rw [abs_of_nonpos hn,neg_div,Real.sin_neg]
      exact neg_le_abs _
  linarith

#print axioms diff_deriv
#print axioms diff_step
#print axioms fifth
#print axioms wave_norm
#print axioms wave_add
#print axioms gap_nonneg
#print axioms gap_continuous
#print axioms gap_dist
#print axioms gap_neg
#print axioms gap_add
#print axioms gap_sub
#print axioms gap_mul
#print axioms gap_sin
#print axioms gap_upper
#print axioms gap_lower
end Helmholtz.Simple.PhaseLift
end
