import Helmholtz.P1JetBound

/-!
Class C. Lemma 5.9, source/main.tex 3202–3218.
The substitution θ ↦ θ + h u is made inside the existing complex
polynomial correction. A separate rescaling of λ is unnecessary for a
uniform bound when the order is fixed and h ≤ 1.
-/
noncomputable section
namespace Helmholtz.P1JetBound
open Helmholtz.Concentration Polynomial
set_option maxHeartbeats 1300000

variable {W : Type*} {ε : W → ℝ} {J : ℕ}
structure Frame (W : Type*) where
  z : W → Plane
  z' : W → Plane
  θ : W → ℝ
  H : W → ℂ
  L : W → ℂ
  ne : ∀ w, H w ≠ 0
  inv : ∀ w, L w ≠ 0

variable (F : Frame W)
def D (Φ : W → PhaseJet) (i k : ℕ) (w : W) :=
  iteratedDeriv k (fun u : ℝ => Φ w i (F.z' w) u - Φ w i (F.z w) u) (F.θ w)
def normalized (Φ : W → PhaseJet) (i k : ℕ) (w : W) :=
  D F Φ i k w * F.H w^k / F.H w^2
def angle (a : W → ℕ → ℂ) (w : W) (i : ℕ) := a w i / F.H w
def value (J : ℕ) (Φ : W → PhaseJet) (a : W → ℕ → ℂ) (d j : ℕ) (w : W) :=
  substituted (Φ w) J (F.z w) (F.z' w) (F.θ w) (a w) d j * F.H w^d / F.H w^2

theorem normalized_power (J n k : ℕ) (a : W → ℕ → ℂ) (w : W) :
    ((correction J (a w))^n).coeff k =
      F.H w^n * ((correction J (angle F a w))^n).coeff k := by
  have h : correction J (a w) = Polynomial.C (F.H w) * correction J (angle F a w) := by
    unfold correction
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc,← map_mul,angle,mul_div_cancel₀ _ (F.ne w)]
  rw [h,mul_pow,← map_pow,Polynomial.coeff_C_mul]

theorem value_eq (J d j : ℕ) (Φ : W → PhaseJet) (a : W → ℕ → ℂ) (w : W) :
    value F J Φ a d j w =
      ∑ i ∈ Finset.range (j+1), ∑ n ∈ Finset.range (j-i+1),
        ((correction J (angle F a w))^n).coeff (j-i) * normalized F Φ i (n+d) w *
          (n.factorial : ℂ)⁻¹ := by
  unfold value substituted
  rw [Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  rw [normalized_power F,normalized,D,pow_add]
  simp only [div_eq_mul_inv]
  ring

variable {F} {Φ Ψ : W → PhaseJet} {a b : W → ℕ → ℂ}

/-- No bound on the common constant term at order (0,0) is needed.
It contributes nothing to any positive coefficient. -/
theorem Paired.substitute (he : ∀ w, 0 ≤ ε w)
    (hd : ∀ i ≤ J, ∀ k ≤ J+1, 0 < i ∨ 0 < k →
      Paired ε (normalized F Φ i k) (normalized F Ψ i k))
    {j : ℕ} (hj : 0 < j) (hj' : j ≤ J) {d : ℕ} (hd' : d ≤ 1)
    (ha : ∀ i, 1 ≤ i → i ≤ j →
      Paired ε (fun w => angle F a w i) (fun w => angle F b w i)) :
    Paired ε (value F J Φ a d j) (value F J Ψ b d j) := by
  change Paired ε (fun w => value F J Φ a d j w) (fun w => value F J Ψ b d j w)
  simp only [value_eq]
  apply Paired.sum he
  intro i hi
  replace hi := Finset.mem_range.mp hi
  apply Paired.sum he
  intro n hn
  replace hn := Finset.mem_range.mp hn
  by_cases hs : 0 < i ∨ 0 < n+d
  · exact ((Paired.power he n (j-i) (show j-i ≤ J by omega)
      (fun l hl hl' => ha l hl (by omega))).mul
      (hd i (by omega) (n+d) (by omega) hs)).mul (Paired.const he _)
  have hz : i = 0 := by omega
  have hn₀ : n = 0 := by omega
  simp only [hz,hn₀,Nat.sub_zero,pow_zero,coeff_one,if_neg hj.ne',zero_mul]
  exact Paired.const he 0

#print axioms normalized_power
#print axioms value_eq
#print axioms Paired.substitute
end Helmholtz.P1JetBound
end
