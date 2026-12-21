import CnLagPolynomial

/-!
Proposition 3.3. Bound the zero of f by its sampled values and the
circle norm. The polynomial on the outer circle is large but its cost
cancels with the product gain from all interpolation zeros.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
namespace Helmholtz.Direct.Interpolation


variable {α K R M B : ℝ} {X : ℕ → ℝ} {N : ℕ} {f : ℂ → ℂ}

theorem side_distance (hK : 0 < K) (hR : 2*K ≤ R)
    {x : ℝ} (hx : |x| ≤ K) {z : ℂ} (hz : ‖z‖ = R) :
    K/(R-K)*‖z-(x:ℂ)‖ ≤ 3*K := by
  have ht := norm_sub_le z (x:ℂ)
  rw [hz,Complex.norm_real,Real.norm_eq_abs] at ht
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left (ht.trans (by linarith : R+|x| ≤ R+K)) hK.le,
    mul_le_mul_of_nonneg_left hR hK.le]

theorem tiny_factor (hK : 0 < K) (hR : 2*K ≤ R) :
    0 < K/(R-K) ∧ K/(R-K) ≤ 1 := by
  have h₀ : 0 < R-K := by linarith
  exact ⟨div_pos hK h₀,(div_le_iff₀ h₀).mpr (by linarith)⟩

theorem on_circle (hα : α < 1) (hK : 0 < K) (hR : 2*K ≤ R) (hN : 1 ≤ N)
    (hs : ∀ i ≤ N, ∀ l ≤ N, i ≠ l → width α K N*(apart i l:ℝ) ≤ |X i-X l|)
    (hX : ∀ i ≤ N, |X i| ≤ K)
    (hM : 0 ≤ M) (hf : ∀ j ≤ N, ‖f (X j:ℂ)‖ ≤ M)
    (hb : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ B) :
    ∀ z : ℂ, ‖z‖ = R →
      ‖(f-interpolant X N f) z‖ ≤ B + sampleCost α N*M/(K/(R-K))^N := by
  intro z hz
  have h₀ := (tiny_factor hK hR).1
  have hh := interpolant_bound hα hK hN hs hM hf h₀.le
    (fun i hi ↦ side_distance hK hR (hX i hi) hz)
  apply (norm_sub_le _ _).trans
  apply add_le_add (hb _ hz)
  rw [le_div_iff₀ (pow_pos h₀ _),mul_comm]
  exact hh

theorem stable_interpolation (hd : RootDivision) (hm : DiskMaximum)
    (hα : α < 1) (hK : 0 < K) (hR : 2*K ≤ R) (hN : 1 ≤ N)
    (hs : ∀ i ≤ N, ∀ l ≤ N, i ≠ l → width α K N*(apart i l:ℝ) ≤ |X i-X l|)
    (hX : ∀ i ≤ N, |X i| ≤ K) (h : Differentiable ℂ f)
    (hM : 0 ≤ M) (hf : ∀ j ≤ N, ‖f (X j:ℂ)‖ ≤ M)
    (hb : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ B) :
    ‖f 0‖ ≤ 2*sampleCost α N*M + B*(K/(R-K))^(N+1) := by
  have hh := on_circle hα hK hR hN hs hX hM hf hb
  have hz (j) (hj : j ∈ Finset.range (N+1)) :
      (f-interpolant X N f) (X j) = 0 := by
    rw [Pi.sub_apply,at_sample hα hK hs f (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),
      sub_self]
  have he := many_zeros hd hm hK (by linarith : K < R) (Finset.range (N+1))
    (fun j hj ↦ hX j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    (fun i hi j hj ↦ separated hα hK hs i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    (h.sub (interpolant_entire X N f)) hz hh
  rw [Finset.card_range,Pi.sub_apply,add_mul,pow_succ,← mul_assoc,← mul_assoc] at he
  have hq := tiny_factor hK hR
  have heq : sampleCost α N*M/(K/(R-K))^N * (K/(R-K))^N = sampleCost α N*M :=
    div_mul_cancel₀ _ (pow_ne_zero _ hq.1.ne')
  rw [heq] at he
  have hp := interpolant_center hα hK hN hs hX hM hf
  have h₀ := norm_sub_norm_le (f 0) (interpolant X N f 0)
  rw [pow_succ]
  linarith only [he,hp,h₀,mul_le_of_le_one_right
    (mul_nonneg (sampleCost_pos hα N).le hM) hq.2]

#print axioms side_distance
#print axioms tiny_factor
#print axioms on_circle
#print axioms stable_interpolation

end Helmholtz.Direct.Interpolation
end
