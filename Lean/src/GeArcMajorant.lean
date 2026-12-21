import GeArcIntegrate

/-!
Lemma 5.6, lines 1805–1811 and 1832–1841. Classification C.
An explicit integrable majorant for the second integration by parts.
No fourth derivative of the amplitude is used.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def quadratic (f g h : Scalar) (x M : ℝ) :=
  |f x| ≤ M*x^2 ∧ |g x| ≤ M*x ∧ |h x| ≤ M

variable {a b M x : ℝ} {f g h : Scalar}

theorem quadratic.grow (hx : 0 ≤ x) {N : ℝ}
    (hf : quadratic f g h x M) (hm : M ≤ N) : quadratic f g h x N :=
  ⟨hf.1.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _)),
    hf.2.1.trans (mul_le_mul_of_nonneg_right hm hx),hf.2.2.trans hm⟩

theorem quadratic.next_bound (hf : quadratic f g h x M) (hx : 0 < x) :
    |next f g x| ≤ 2*M := by
  unfold next
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_div,abs_of_pos hx,abs_of_pos (pow_pos hx 2),two_mul]
  exact add_le_add ((div_le_iff₀ hx).mpr hf.2.1)
    ((div_le_iff₀ (pow_pos hx 2)).mpr hf.1)

theorem quadratic.twice_bound (hf : quadratic f g h x M) (hx : 0 < x) :
    |twice f g h x| ≤ 7*M/x^2 := by
  unfold twice
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  simp only [abs_div,abs_mul,abs_pow,abs_of_pos hx,abs_of_pos (by norm_num : (0:ℝ)<3)]
  have h₁ := div_le_div_of_nonneg_right hf.2.2 (pow_pos hx 2).le
  have h₂ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf.2.1 (by norm_num : (0:ℝ) ≤ 3)) (pow_pos hx 3).le
  have h₃ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf.1 (by norm_num : (0:ℝ) ≤ 3)) (pow_pos hx 4).le
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
  field_simp <;> ring
theorem inv_square_cont (ha : 0 < a) (M : ℝ) (b : ℝ) :
    ContinuousOn (fun x ↦ M/x^2) (Icc a b) :=
  continuousOn_const.div (continuousOn_id.pow 2)
    (fun _ hx ↦ pow_ne_zero _ (ha.trans_le hx.1).ne')

theorem inv_square (ha : 0 < a) (hab : a ≤ b) (hm : 0 ≤ M) :
    (∫ x in a..b, M/x^2) ≤ M/a := by
  have hd (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt (fun u ↦ -M/u) (M/x^2) x := by
    have ht := (ha.trans_le hx.1).ne'
    have hg := (hasDerivAt_const x (-M)).div (hasDerivAt_id' x) ht
    refine hg.congr_deriv ?_
    ring
  have hi : IntervalIntegrable (fun x ↦ M/x^2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact inv_square_cont ha _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (show ContinuousOn (fun x ↦ -M/x) (Icc a b) from
      fun _ hx ↦ (hd _ hx).continuousAt.continuousWithinAt)
    (fun _ hx ↦ hd _ (Ioo_subset_Icc_self hx)) hi
  rw [he,neg_div,neg_div]
  linarith [div_nonneg hm (ha.le.trans hab)]

theorem twice_outer_bound (ha : 0 < a) (hab : a ≤ b) (hm : 0 ≤ M)
    (hf : Twice f g h a b) (hp : ∀ x ∈ Icc a b, quadratic f g h x M) (κ : ℝ) :
    ‖osc κ a b (twice f g h)‖ ≤ 7*M/a :=
  (arc_weight hab κ (twice_cont ha hf) (inv_square_cont ha (7*M) b)
    (fun x hx ↦ (hp x hx).twice_bound (ha.trans_le hx.1))).trans
      (inv_square ha hab (by positivity))

#print axioms quadratic.grow
#print axioms quadratic.next_bound
#print axioms quadratic.twice_bound
#print axioms inv_square_cont
#print axioms inv_square
#print axioms twice_outer_bound
end Helmholtz.Simple.FiniteMorse.RealArc
end
