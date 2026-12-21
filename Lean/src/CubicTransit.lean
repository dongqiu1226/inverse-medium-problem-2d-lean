import SignedRay

/- The error is controlled by the product of two C¹ norms and one C²
norm. In particular, the sign-reversed travel-time difference has no
quadratic error on a chord with zero first moment. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial
open Lines Lines.Endpoint BTwo

theorem from_square_difference {p q e : ℝ} (hp : 0 < p) (hq : 0 < q)
    (he : 0 ≤ e) (hb : q^2-p^2 ≤ e*p) : q-p ≤ e := by
  apply le_of_mul_le_mul_right _ (add_pos hq hp)
  linarith [mul_nonneg he hq.le]

theorem signed_cubic {g : Plane → ℝ} {ε δ : ℝ}
    (hc : cap g ε δ) (hn : cap (fun z => -g z) ε δ)
    (hle : ε ≤ δ) (hd : δ ≤ 1/2000)
    {x y : Plane} (hx : x ∈ K) (hy : y ∈ K)
    (hz : firstVariation g x y = 0) :
    |optical (fun z => 1+g z) x y - optical (fun z => 1+ -g z) x y| ≤
      3872*δ*ε^2 := by
  have hδ := ((abs_nonneg _).trans (hc.2.2.1 x)).trans hle
  have he : 0 ≤ 3872*δ*ε^2 := by positivity
  by_cases h : x = y
  · subst y
    rw [optical_zero _ hx,optical_zero _ hx,sub_self,abs_zero]
    exact he
  have hi : (∫ t in (0:ℝ)..1, g (chord x y t)) = 0 :=
    (mul_eq_zero.mp hz).resolve_left
      (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))) (by norm_num)).ne'
  have hc' : cap (fun z => - -g z) ε δ := by simpa only [neg_neg] using hc
  obtain ⟨hp,hq,hu⟩ := reflected_square hc hn hle hd hx hy h
  obtain ⟨_,_,hv⟩ := reflected_square hn hc' hle hd hx hy h
  simp only [neg_neg,intervalIntegral.integral_neg,hi,neg_zero,mul_zero,add_zero] at hu hv
  rw [abs_le]
  exact ⟨by linarith [from_square_difference hp hq he (by linarith)],
    from_square_difference hq hp he (by linarith)⟩

theorem signed_profile_cap {q : Plane → ℝ} {r : ℕ} {N a b m J : ℝ}
    (hr : 2 ≤ r) (hq : ContDiff ℝ r q) (hN : 1 ≤ N) (hJ : 0 < J)
    (hs : tsupport (profile q N 1) ⊆ K)
    (hj : ∀ i : ℕ, i ≤ r → ∀ z,
      ‖iteratedFDeriv ℝ i (profile q N a) z‖ ≤ |b| * J*N^((i:ℝ)-m)) :
    cap (profile q N a) (|b| * J*N^((1:ℝ)-m)) (|b| * J*N^((2:ℝ)-m)) := by
  have hsub : tsupport (profile q N a) ⊆ tsupport (profile q N 1) := by
    apply closure_mono
    intro z hz
    change profile q N a z ≠ 0 at hz
    change profile q N 1 z ≠ 0
    simp only [profile,one_mul] at hz ⊢
    exact fun hh => hz (by rw [hh,mul_zero])
  refine ⟨(profile_reg hq N a).of_le (by exact_mod_cast hr),hsub.trans hs,?_,?_,?_⟩
  · intro z
    have hu := hj 0 (by omega) z
    simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Nat.cast_zero] at hu
    apply hu.trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN (by linarith : (0:ℝ)-m ≤ 1-m)) (by positivity)
  · intro z
    simpa only [norm_iteratedFDeriv_one,Nat.cast_one] using hj 1 (by omega) z
  intro z
  simpa using hj 2 hr z

theorem cubic_profile {q : Plane → ℝ} {r : ℕ} {N m b J : ℝ}
    (hr : 2 ≤ r) (hq : ContDiff ℝ r q) (hN : 1 ≤ N) (hJ : 0 < J)
    (hm : 2 ≤ m) (hb : |b| ≤ (1/2000)/J)
    (hs : tsupport (profile q N 1) ⊆ K)
    (hj : ∀ i : ℕ, i ≤ r → ∀ z,
      ‖iteratedFDeriv ℝ i (profile q N (amplitude N m b)) z‖ ≤ |b| * J*N^((i:ℝ)-m))
    (hj' : ∀ i : ℕ, i ≤ r → ∀ z,
      ‖iteratedFDeriv ℝ i (profile q N (amplitude N m (-b))) z‖ ≤ |-b| * J*N^((i:ℝ)-m))
    {x y : Plane} (hx : x ∈ K) (hy : y ∈ K) (hz : firstVariation (profile q N 1) x y = 0) :
    let a := amplitude N m b
    let f := profile q N 1
    |transit f a x y - transit f (-a) x y| ≤ 3872*(|b| * J)^3/N^(3*m-4) := by
  let a := amplitude N m b
  let f := profile q N 1
  let g := profile q N a
  have hp := zero_lt_one.trans_le hN
  have he : profile q N (amplitude N m (-b)) = fun z => -g z := by
    funext z
    simp [profile,amplitude,a,g,neg_div,neg_mul]
  have hc := signed_profile_cap hr hq hN hJ hs hj
  have hn := signed_profile_cap hr hq hN hJ hs hj'
  rw [he,abs_neg] at hn
  have hm₁ : |b| * J*N^((1:ℝ)-m) ≤ |b| * J*N^((2:ℝ)-m) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by linarith)) (by positivity)
  have hm₂ : |b| * J*N^((2:ℝ)-m) ≤ 1/2000 := by
    have hpow : N^((2:ℝ)-m) ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hN
        (show (2:ℝ)-m ≤ 0 by linarith)
    exact (mul_le_of_le_one_right (by positivity) hpow).trans ((le_div_iff₀ hJ).mp hb)
  have hfg (z : Plane) : g z = a*f z := by simp [g,f,profile]
  have hzero : firstVariation g x y = 0 := by
    calc
      _ = a * firstVariation f x y := by
        unfold firstVariation
        simp_rw [hfg]
        rw [intervalIntegral.integral_const_mul]
        ring
      _ = 0 := by rw [show firstVariation f x y = 0 from hz,mul_zero]
  have hgap := signed_cubic hc hn hm₁ hm₂ hx hy hzero
  have hm₃ : medium f a = fun z => 1+g z := by funext z; rw [medium,hfg]
  have hm₄ : medium f (-a) = fun z => 1+ -g z := by funext z; rw [medium,hfg,neg_mul]
  change |transit f a x y - transit f (-a) x y| ≤ _
  rw [transit,transit,distance_eq,distance_eq,← medium_eq,← medium_eq,hm₃,hm₄]
  apply hgap.trans_eq
  have hpow : N^((2:ℝ)-m)*(N^((1:ℝ)-m))^2 * N^(3*m-4) = 1 := by
    rw [pow_two,← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_add hp,
      show 2-m+(1-m+(1-m))+(3*m-4) = 0 by ring,Real.rpow_zero]
  rw [eq_div_iff (Real.rpow_pos_of_pos hp (3*m-4)).ne']
  calc
    _ = 3872*(|b| * J)^3 * (N^((2:ℝ)-m)*(N^((1:ℝ)-m))^2*N^(3*m-4)) := by ring
    _ = _ := by rw [hpow,mul_one]

#print axioms from_square_difference
#print axioms signed_cubic
#print axioms signed_profile_cap
#print axioms cubic_profile
end Helmholtz.Concentration.Virial
end
