import GeRootBound

/-!
Appendix B.2, line 3001. Classification A.
Taylor approximation on a real segment by repeated application of
the mean value theorem. The bound is stated for a normalized last
derivative. The harmless factorial is retained in the final constant.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def polyAt (f : ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range (n+1), t^j * rc f 0 j

theorem polyAt_zero (f : ℝ → ℝ) (n : ℕ) : polyAt f n 0 = f 0 := by
  unfold polyAt
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos n))]
  · simp [rc_zero]
  · intro i _ hi
    simp [zero_pow hi]

theorem polyAt_term (f : ℝ → ℝ) (t : ℝ) (j : ℕ) :
    HasDerivAt (fun u : ℝ ↦ u^(j+1) * rc f 0 (j+1))
      (t^j * rc (deriv f) 0 j) t := by
  rw [rc_shift]
  have h := ((hasDerivAt_id' t).pow (j+1)).mul_const (rc f 0 (j+1))
  convert! h using 1
  simp
  ring

theorem polyAt_step (f : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (polyAt f (n+1)) (polyAt (deriv f) n t) t := by
  have hd : HasDerivAt
      (fun u : ℝ ↦ ∑ j ∈ Finset.range (n+1), u^(j+1)*rc f 0 (j+1))
      (∑ j ∈ Finset.range (n+1), t^j*rc (deriv f) 0 j) t :=
    HasDerivAt.fun_sum (fun j _ ↦ polyAt_term f t j)
  have he : polyAt f (n+1) =
      fun u ↦ (∑ j ∈ Finset.range (n+1), u^(j+1)*rc f 0 (j+1)) + f 0 := by
    funext u
    rw [polyAt,Finset.sum_range_succ']
    simp [rc_zero]
  rw [he]
  exact hd.add_const _

theorem anchored_mvt {f g : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hc : ContinuousOn f (Icc 0 h)) (h₀ : f 0 = 0)
    (hd : ∀ s ∈ Ioo 0 h, HasDerivAt f (g s) s) :
    ∃ u ∈ Ioo 0 h, |f h| = |g u| * h := by
  obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope f hh hc
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
  rw [(hd u hu).deriv,h₀,sub_zero,sub_zero] at he
  refine ⟨u,hu,?_⟩
  rw [← (eq_div_iff hh.ne').mp he,abs_mul,abs_of_pos hh]

theorem scalar_taylor {n : ℕ} {f : ℝ → ℝ} {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    (hc : ∀ s ∈ Icc 0 h, NearC (n+1) f s)
    (hd : ∀ s ∈ Icc 0 h, |rc f s (n+1)| ≤ B) :
    |f h - polyAt f n h| ≤ ((n+1).factorial:ℝ)*B*h^(n+1) := by
  induction n generalizing f h B with
  | zero =>
    have he : polyAt f 0 h = f 0 := by simp [polyAt,rc_zero]
    obtain ⟨u,hu,hf⟩ := anchored_mvt (f := fun t ↦ f t - f 0) (g := deriv f) hh
      ((show ContinuousOn f (Icc 0 h) from
        fun t ht ↦ (hc _ ht).at_point.continuousAt.continuousWithinAt).sub continuousOn_const)
      (sub_self _) (fun t ht ↦
        ((hc t (Ioo_subset_Icc_self ht)).diff le_rfl).hasDerivAt.sub_const _)
    have h₁ : |deriv f u| ≤ B := by
      simpa [rc,iteratedDeriv_one] using hd u (Ioo_subset_Icc_self hu)
    rw [he,hf]
    simpa using mul_le_mul_of_nonneg_right h₁ hh.le
  | succ n ih =>
    let R := fun t ↦ f t - polyAt f (n+1) t
    let V := fun t ↦ deriv f t - polyAt (deriv f) n t
    have hr (t : ℝ) (ht : t ∈ Icc 0 h) : HasDerivAt R (V t) t :=
      ((hc t ht).diff (by omega)).hasDerivAt.sub (polyAt_step f n t)
    have hr₀ : R 0 = 0 := by simp [R,polyAt_zero]
    obtain ⟨u,hu,he⟩ := anchored_mvt (f := R) (g := V) hh
      (fun t ht ↦ (hr _ ht).continuousAt.continuousWithinAt)
      hr₀ (fun t ht ↦ hr _ (Ioo_subset_Icc_self ht))
    have hsub : Icc 0 u ⊆ Icc 0 h := Icc_subset_Icc le_rfl hu.2.le
    have hd₁ (s : ℝ) (hs : s ∈ Icc 0 u) :
        |rc (deriv f) s (n+1)| ≤ ((n+2:ℕ):ℝ)*B := by
      rw [rc_shift,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((n+2:ℕ):ℝ))]
      exact mul_le_mul_of_nonneg_left (hd _ (hsub hs)) (by positivity)
    have hi := ih hu.1 (mul_nonneg (by positivity) hB)
      (fun t ht ↦ (hc t (hsub ht)).deriv_at) hd₁
    change |R h| ≤ _
    rw [he,Nat.factorial_succ (n+1),Nat.cast_mul,pow_succ h (n+1)]
    calc
      _ ≤ (((n+1).factorial:ℝ)*(((n+2:ℕ):ℝ)*B)*u^(n+1))*h :=
        mul_le_mul_of_nonneg_right hi hh.le
      _ ≤ (((n+1).factorial:ℝ)*(((n+2:ℕ):ℝ)*B)*h^(n+1))*h := by
        have h₀ := hu.1
        gcongr
        exact hu.2.le
      _ = _ := by ring

#print axioms polyAt_zero
#print axioms polyAt_term
#print axioms polyAt_step
#print axioms anchored_mvt
#print axioms scalar_taylor
end Helmholtz.Concentration.BTwo.Ge
end
