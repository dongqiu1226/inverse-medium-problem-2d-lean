import ScTubeForm

/-!
Lemma 4.2, lines 866–889. The induction controls squared
norms. It costs exactly one factor τ per layer before taking
the square root. The constants are fixed before the input
and h, with no time discretization of the propagated wave.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


theorem derivative_ceiling {f : ℝ → ℝ} {s T B : ℝ}
    (hs : s ∈ Icc 0 T)
    (hd : ∀ t ∈ Icc 0 T, ∃ v, HasDerivAt f v t ∧ v ≤ B) :
    f s ≤ f 0 + s*B := by
  rcases hs.1.eq_or_lt with he | hp
  · rw [← he,zero_mul,add_zero]
  have hx (t : ℝ) (ht : t ∈ Icc 0 s) : DifferentiableAt ℝ f t := by
    obtain ⟨_,h,_⟩ := hd t ⟨ht.1,ht.2.trans hs.2⟩
    exact h.differentiableAt
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f hp
    (fun u hu => (hx u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hx u ⟨hu.1.le,hu.2.le⟩).differentiableWithinAt)
  obtain ⟨v,hv,hb⟩ := hd t ⟨ht.1.le,ht.2.le.trans hs.2⟩
  rw [hv.deriv,sub_zero] at he
  rw [he] at hb
  linarith [(div_le_iff₀ hp).mp hb]

variable {F : ℕ → ℝ → ℝ} {N n : ℕ} {B K T τ : ℝ}

theorem tube_ladder (hb : 0 ≤ B) (hk : 0 ≤ K) (ht : 0 ≤ T)
    (hτ : 0 ≤ τ) (hu : τ ≤ 1)
    (top : ∀ s ∈ Icc 0 T, F N s ≤ B)
    (initial : ∀ j < N, F j 0 ≤ τ^N * B)
    (hd : ∀ j < N, ∀ s ∈ Icc 0 T, ∃ v,
      HasDerivAt (F j) v s ∧ v ≤ K * (τ * F (j+1) s + τ^N * B)) :
    ∀ j n : ℕ, j+n=N → ∀ s ∈ Icc 0 T,
      F j s ≤ (1+2*T*K)^n * τ^n * B := by
  intro j n
  induction n generalizing j with
  | zero =>
    intro he s hs
    simp only [Nat.add_zero] at he
    subst j
    simpa using top s hs
  | succ n ih =>
    intro he s hs
    have hj : j < N := by omega
    have hn : n+1 ≤ N := by omega
    let D := (1+2*T*K)^n * τ^(n+1) * B
    have hd' : 0 ≤ D := by unfold D; positivity
    have hm : τ^N * B ≤ D := by
      unfold D
      refine mul_le_mul_of_nonneg_right ?_ hb
      have h₁ : 1 ≤ (1+2*T*K)^n :=
        one_le_pow₀ (le_add_of_nonneg_right (by positivity))
      exact (pow_le_pow_of_le_one hτ hu hn).trans
        (le_mul_of_one_le_left (by positivity) h₁)
    have hceil (u : ℝ) (hu' : u ∈ Icc 0 T) :
        ∃ v, HasDerivAt (F j) v u ∧ v ≤ K*(D+D) := by
      obtain ⟨v,hdv,hv⟩ := hd j hj u hu'
      refine ⟨v,hdv,hv.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ hm) hk)⟩
      refine (mul_le_mul_of_nonneg_left (ih (j+1) (by omega) u hu') hτ).trans_eq ?_
      unfold D
      rw [pow_succ]
      ring
    have h := derivative_ceiling hs hceil
    have h' := (initial j hj).trans hm
    have hs' := mul_le_mul_of_nonneg_right hs.2 (show 0 ≤ K*(D+D) by positivity)
    refine (h.trans (add_le_add h' hs')).trans_eq ?_
    unfold D
    rw [pow_succ (1 + 2*T*K)]
    ring

theorem tube_bottom (hb : 0 ≤ B) (hk : 0 ≤ K) (ht : 0 ≤ T)
    (hτ : 0 ≤ τ) (hu : τ ≤ 1)
    (top : ∀ s ∈ Icc 0 T, F N s ≤ B)
    (initial : ∀ j < N, F j 0 ≤ τ^N * B)
    (hd : ∀ j < N, ∀ s ∈ Icc 0 T, ∃ v,
      HasDerivAt (F j) v s ∧ v ≤ K * (τ * F (j+1) s + τ^N * B)) :
    F 0 T ≤ (1+2*T*K)^N * τ^N * B :=
  tube_ladder hb hk ht hτ hu top initial hd 0 N (zero_add _) T ⟨ht,le_rfl⟩


def micro (h : ℝ) := h ^ (1/40:ℝ)

theorem micro_pow {h M : ℝ} (hh : 0 < h) (hu : h ≤ 1)
    (hN : 80*M ≤ (N:ℝ)) : micro h ^ N ≤ (h^M)^2 := by
  have hp : 2*M ≤ (1/40:ℝ)*(N:ℝ) := by linarith
  have ht := Real.rpow_le_rpow_of_exponent_ge hh hu hp
  rw [mul_comm (2:ℝ) M,Real.rpow_mul hh.le,Real.rpow_mul hh.le,
    Real.rpow_two,Real.rpow_natCast] at ht
  exact ht

theorem micro_lift {h M C a b : ℝ} (hh : 0 < h) (hu : h ≤ 1)
    (hN : 80*M ≤ (N:ℝ)) (hc : 0 ≤ C) (hb : 0 ≤ b)
    (he : a^2 ≤ C * micro h^N * b^2) : a ≤ (C+1)*h^M*b := by
  have hs := mul_le_mul (show C ≤ (C+1)^2 by nlinarith [sq_nonneg C])
    (micro_pow hh hu hN) (show 0 ≤ micro h ^ N by unfold micro; positivity) (sq_nonneg _)
  have ht : a^2 ≤ ((C+1)*h^M*b)^2 := by
    rw [mul_pow,mul_pow]
    exact he.trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  have hp : 0 ≤ (C+1)*h^M*b := by positivity
  nlinarith

theorem sufficient_depth (M : ℝ) : ∃ N : ℕ, 80*M < (N:ℝ) :=
  exists_nat_gt _

theorem lifted_norm {h M C : ℝ} (hh : 0 < h) (hu : h ≤ 1)
    (hN : 80*M ≤ (N:ℝ)) (hc : 0 ≤ C) {L : Op}
    (he : ∀ u : Signal, ‖L u‖^2 ≤ C * micro h^N * ‖u‖^2) :
    ‖L‖ ≤ (C+1)*h^M := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  exact fun u => micro_lift hh hu hN hc (norm_nonneg _) (he u)

#print axioms derivative_ceiling
#print axioms tube_ladder
#print axioms tube_bottom
#print axioms micro_pow
#print axioms micro_lift
#print axioms sufficient_depth
#print axioms lifted_norm

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
