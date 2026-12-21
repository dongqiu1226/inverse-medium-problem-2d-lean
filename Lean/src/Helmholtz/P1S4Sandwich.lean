import Helmholtz.Interfaces

/-! Lemma 4.2, lines 895–898, C. An operator-algebra version of
the interpolation step. The fourth power suffices for arbitrary
orders. No complex interpolation theorem is used. -/
noncomputable section
open Helmholtz.Interfaces ContinuousLinearMap
open scoped InnerProduct ContDiff
namespace Helmholtz.P1S4Sandwich

section Algebra
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
local notation "Endo" => X →L[ℂ] X

def middle (J C : Endo) : Endo := J† ∘L C ∘L J
def outer (J C : Endo) : Endo := J ∘L J† ∘L C ∘L J ∘L J†

theorem fourth (J C : Endo) (hj : ‖J‖ ≤ 1) :
    ‖middle J C‖^4 ≤ ‖C‖^3 * ‖outer J C‖ := by
  let A := middle J C
  let T := A† ∘L A
  have ht : T† = T := by simp [T,adjoint_comp]
  have he : ‖T ∘L T‖ = ‖A‖^4 := by
    have hh := norm_adjoint_comp_self T
    rw [ht] at hh
    rw [hh]
    unfold T
    rw [norm_adjoint_comp_self]
    ring
  have ident : T ∘L T =
      (J† ∘L C†) ∘L outer J C ∘L (C† ∘L J) ∘L A := by
    simp only [T,A,middle,outer,adjoint_comp,adjoint_adjoint,comp_assoc]
  have h₁ : ‖J† ∘L C†‖ ≤ ‖C‖ := by
    refine (opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) hj
  have h₂ : ‖C† ∘L J‖ ≤ ‖C‖ := by
    refine (opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_right (norm_nonneg _) hj
  have h₃ : ‖A‖ ≤ ‖C‖ := by
    unfold A middle
    refine (opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    refine (mul_le_of_le_one_left (norm_nonneg _) hj).trans ?_
    exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hj)
  change ‖A‖^4 ≤ _
  rw [← he,ident]
  have h₄ := (opNorm_comp_le (C† ∘L J) A).trans
    (mul_le_mul h₂ h₃ (norm_nonneg _) (norm_nonneg _))
  have h₅ := (opNorm_comp_le (outer J C) ((C† ∘L J) ∘L A)).trans
    (mul_le_mul_of_nonneg_left h₄ (norm_nonneg _))
  exact ((opNorm_comp_le _ _).trans (mul_le_mul h₁ h₅
    (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

theorem gain (J C : Endo) (hj : ‖J‖ ≤ 1) {A h : ℝ} (ha : 0 ≤ A) (hh : 0 < h)
    (n : ℕ) (hc : ‖C‖ ≤ A) (ho : ‖outer J C‖ ≤ A*h^(4*n)) :
    ‖middle J C‖ ≤ A*h^n := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  refine ((fourth J C hj).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc 3)
    ho (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [mul_comm 4 n,pow_mul]
  ring

end Algebra

abbrev Row := State →L[ℝ] ℂ

def pairing (A : Op) : Row →L[ℝ] State →L[ℝ] ℂ :=
  (compL ℝ State State ℂ).flip (A.restrictScalars ℝ)

theorem pairing_bound (A : Op) : ‖pairing A‖ ≤ ‖A‖ := by
  refine (pairing A).opNorm_le_bound (norm_nonneg _) ?_
  intro F
  change ‖F.comp (A.restrictScalars ℝ)‖ ≤ _
  rw [mul_comm]
  exact (opNorm_comp_le _ _).trans_eq (by rw [norm_restrictScalars])

def comb (j : ℕ) : ℝ := ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)

theorem derivative (f : Pair → Row) (g : Pair → State) (A : Op)
    (j : ℕ) (x : Pair) {D : ℝ} (hd : 0 ≤ D)
    (hf : ContDiff ℝ j f) (hg : ContDiff ℝ j g)
    (h₁ : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f x‖ ≤ D)
    (h₂ : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g x‖ ≤ D) :
    ‖iteratedFDeriv ℝ j (fun y => f y (A (g y))) x‖ ≤ ‖A‖ * (comb j * D^2) := by
  have h := (pairing A).norm_iteratedFDeriv_le_of_bilinear hf hg x (n:=j) le_rfl
  refine h.trans (mul_le_mul (pairing_bound A) ?_ (by positivity) (norm_nonneg _))
  unfold comb
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h₁ i (Nat.le_of_lt_succ
    (Finset.mem_range.mp hi))) (by positivity)) (h₂ _ (Nat.sub_le _ _))
    (norm_nonneg _) (by positivity)

#print axioms fourth
#print axioms gain
#print axioms pairing_bound
#print axioms derivative
end Helmholtz.P1S4Sandwich
end
