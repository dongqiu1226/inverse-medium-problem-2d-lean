import GeArcUniform

/-!
Lemma 5.6, lines 1792–1793. Classification C.
The correction amplitude needs only one continuous derivative.
Neither endpoint is required to vanish for this estimate.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {b M d κ : ℝ} {f g : Scalar}

theorem edge_norm (f : Scalar) (a b κ : ℝ) :
    ‖edge κ a b f‖ ≤ |f b| + |f a| := by
  unfold edge
  refine (norm_sub_le _ _).trans_eq ?_
  simp only [norm_mul,norm_quad,one_mul,Complex.norm_real,Real.norm_eq_abs]

theorem first_outer (hd : 0 < d) (hb : d ≤ b) (hm : 0 ≤ M) (hf : First f g d b)
    (hc : ∀ x ∈ Icc d b, |f x| ≤ M ∧ |g x| ≤ M) (κ : ℝ) :
    |κ| * ‖osc κ d b f‖ ≤ (b+3)*M/d := by
  have hb₀ := hd.trans_le hb
  have hh (x : ℝ) (hx : x ∈ Icc d b) : |divide f x| ≤ M/d := by
    rw [divide,abs_div,abs_of_pos (hd.trans_le hx.1)]
    exact (div_le_div_of_nonneg_right (hc _ hx).1 (hd.trans_le hx.1).le).trans
      (div_le_div_of_nonneg_left hm hd hx.1)
  have he := (edge_norm (divide f) d b κ).trans
    (add_le_add (hh b ⟨hb,le_rfl⟩) (hh d ⟨le_rfl,hb⟩))
  have h₁ (x : ℝ) (hx : x ∈ Icc d b) : |next f g x| ≤ ((b+1)*M)/x^2 := by
    have hx₀ := hd.trans_le hx.1
    unfold next
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_div,abs_pow,abs_of_pos hx₀]
    calc
      _ = (|g x| * x + |f x|)/x^2 := by field_simp
      _ ≤ (M*b + M)/x^2 := div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul (hc x hx).2 hx.2 hx₀.le hm) (hc x hx).1) (sq_nonneg x)
      _ = _ := by ring
  have h₂ := (arc_weight hb κ (next_cont hd hf)
    (inv_square_cont hd ((b+1)*M) b) h₁).trans (inv_square hd hb (by positivity))
  rw [← norm_rate,← norm_mul,arc_parts hd hb κ hf.cont (first_divide hd hf)]
  exact (norm_sub_le _ _).trans ((add_le_add he h₂).trans_eq (by ring))

theorem first_right (hd : 0 < d) (hb : 0 ≤ b) (hm : 0 ≤ M) (hf : First f g 0 b)
    (hc : ∀ x ∈ Icc 0 b, |f x| ≤ M ∧ |g x| ≤ M) (hk : |κ| * d^2 = 1) :
    ‖osc κ 0 b f‖ ≤ (b+4)*M*d := by
  have hi (y : ℝ) (hy : y ∈ Icc 0 b) (ht : y ≤ d) : ‖osc κ 0 y f‖ ≤ M*d := by
    have hs := Icc_subset_Icc (le_refl (0:ℝ)) hy.2
    refine (arc_bound hy.1 κ (hf.cont.mono hs) (fun x hx ↦ (hc x (hs hx)).1)).trans ?_
    rw [sub_zero,mul_comm y]
    exact mul_le_mul_of_nonneg_left ht hm
  rcases le_total b d with ht|ht
  · refine (hi b ⟨hb,le_rfl⟩ ht).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hm (by linarith)) hd.le
  have hs := Icc_subset_Icc hd.le (le_refl b)
  have hh := first_outer hd ht hm (hf.mono hs) (fun x hx ↦ hc _ (hs hx)) κ
  have ho := mul_le_mul_of_nonneg_right hh (sq_nonneg d)
  rw [mul_right_comm _ _ (d^2),hk,one_mul,
    show (b+3)*M/d*d^2 = (b+3)*M*d by field_simp] at ho
  rw [arc_join hd.le ht κ hf.cont]
  exact (norm_add_le _ _).trans
    ((add_le_add (hi d ⟨hd.le,ht⟩ le_rfl) ho).trans_eq (by ring))

#print axioms edge_norm
#print axioms first_outer
#print axioms first_right
end Helmholtz.Simple.FiniteMorse.RealArc
end
