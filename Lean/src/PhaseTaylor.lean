import PhaseRegular

/-!
Lemma 5.4, finite regularity endpoint interpolation. Taylor remainders
come from four uses of the mean value theorem and one Lipschitz bound.
The deliberately non-sharp constant avoids any fifth derivative.
-/
noncomputable section
namespace Helmholtz.Simple.PhaseLift
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

theorem primitive_order {f g : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M) {k : ℕ}
    (hd : ∀ t, HasDerivAt f (g t) t) (h₀ : f 0 = 0)
    (hb : ∀ t, |g t| ≤ M*|t|^k) (t : ℝ) :
    |f t| ≤ M*|t|^(k+1) := by
  have hc : Differentiable ℝ f := fun s => (hd s).differentiableAt
  have hstep (a b : ℝ) (hab : a < b) (hsub : ∀ u ∈ Ioo a b, |u| ≤ |t|) :
      |f b-f a| ≤ (M*|t|^k)*|b-a| := by
    obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope f hab hc.continuous.continuousOn hc.differentiableOn
    have hl := (hb s).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hsub s hs) k) hm)
    rw [(hd s).deriv] at he
    rwa [he,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hab.ne'))] at hl
  rw [pow_succ,← mul_assoc]
  rcases lt_trichotomy t 0 with ht|ht|ht
  · have h := hstep t 0 ht (fun u hu => by
      rw [abs_of_neg hu.2,abs_of_neg ht]; exact neg_le_neg hu.1.le)
    simpa [h₀] using h
  · simp [ht,h₀]
  · have h := hstep 0 t ht (fun u hu => by
      rw [abs_of_pos hu.1,abs_of_pos ht]; exact hu.2.le)
    simpa [h₀] using h

def cubic (a b c d t : ℝ) := a + t*b + t^2*(c/2) + t^3*(d/6)
def quartic (a b c d e t : ℝ) := cubic a b c d t + t^4*(e/24)

theorem cubic_deriv (a b c d t : ℝ) :
    HasDerivAt (cubic a b c d) (b+t*c+t^2*(d/2)) t := by
  have hi := hasDerivAt_id' t
  have h := ((((hi.mul_const b).const_add a).add
    ((hi.pow 2).mul_const (c/2))).add ((hi.pow 3).mul_const (d/6)))
  convert h using 1 <;> (try rfl)
  all_goals norm_num [cubic]
  <;> ring

theorem quartic_deriv (a b c d e t : ℝ) :
    HasDerivAt (quartic a b c d e) (cubic b c d e t) t := by
  have h := (cubic_deriv a b c d t).add (((hasDerivAt_id' t).pow 4).mul_const (e/24))
  convert h using 1 <;> (try rfl)
  all_goals norm_num [quartic,cubic]
  <;> ring

theorem taylor_four {f g h j k : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    (hh : ∀ t, HasDerivAt h (j t) t) (hj : ∀ t, HasDerivAt j (k t) t)
    (hk : ∀ t, |k t - k 0| ≤ M * |t|) (t : ℝ) :
    |f t - quartic (f 0) (g 0) (h 0) (j 0) (k 0) t| ≤ M * |t|^5 := by
  have hb₃ (x : ℝ) : |j x - (j 0+x*k 0)| ≤ M * |x|^2 := by
    have hd (s : ℝ) : HasDerivAt (fun u => j u - (j 0+u*k 0)) (k s-k 0) s := by
      simpa only [one_mul] using! (hj s).sub (((hasDerivAt_id' s).mul_const (k 0)).const_add (j 0))
    exact primitive_order hm (k := 1) hd (by simp) (by simpa using hk) x
  have hb₂ (x : ℝ) : |h x - (h 0+x*j 0+x^2*(k 0/2))| ≤ M * |x|^3 := by
    have hd (s : ℝ) : HasDerivAt (fun u => h u - (h 0+u*j 0+u^2*(k 0/2)))
        (j s - (j 0+s*k 0)) s := by
      have he : cubic (h 0) (j 0) (k 0) 0 = fun u => h 0+u*j 0+u^2*(k 0/2) := by
        funext u
        simp [cubic]
      simpa [he] using! (hh s).sub (cubic_deriv (h 0) (j 0) (k 0) 0 s)
    exact primitive_order hm (k := 2) hd (by simp) hb₃ x
  have hb₁ (x : ℝ) : |g x - cubic (g 0) (h 0) (j 0) (k 0) x| ≤ M * |x|^4 :=
    primitive_order hm (k := 3)
      (fun s => (hg s).sub (cubic_deriv (g 0) (h 0) (j 0) (k 0) s))
      (by simp [cubic]) hb₂ x
  exact primitive_order hm (k := 4)
    (fun s => (hf s).sub (quartic_deriv (f 0) (g 0) (h 0) (j 0) (k 0) s))
    (by simp [quartic,cubic]) hb₁ t

def stencil (f : ℝ → ℝ) (r : ℝ) := f (-2*r)-8*f (-r)+8*f r-f (2*r)

theorem stencil_exact (a b c d e r : ℝ) :
    stencil (quartic a b c d e) r = 12*r*b := by
  unfold stencil quartic cubic
  ring

theorem stencil_error {f : ℝ → ℝ} {a b c d e M r : ℝ} (hr : 0 ≤ r)
    (h : ∀ t, |f t-quartic a b c d e t| ≤ M*|t|^5) :
    |stencil f r-12*r*b| ≤ 80*M*r^5 := by
  have h₁ := abs_le.mp (h (-2*r))
  have h₂ := abs_le.mp (h (-r))
  have h₃ := abs_le.mp (h r)
  have h₄ := abs_le.mp (h (2*r))
  simp only [abs_mul,abs_neg,abs_of_nonneg hr,abs_of_pos (by norm_num : (0:ℝ)<2)] at h₁ h₂ h₃ h₄
  rw [← stencil_exact a b c d e r]
  unfold stencil
  apply abs_le.mpr
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2]

#print axioms primitive_order
#print axioms cubic_deriv
#print axioms quartic_deriv
#print axioms taylor_four
#print axioms stencil_exact
#print axioms stencil_error
end Helmholtz.Simple.PhaseLift
end
