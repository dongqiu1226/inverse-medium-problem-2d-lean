import Helmholtz.P1S6Index

/-! Lemma 6.3, lines 2513–2555. Class C. Uniform frequency confinement and derivatives of the kinetic energy on each fixed compact momentum ball. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

def p (N : ℝ) (x : Phase E) := ‖mom x‖^2 - M.index N x

omit [FiniteDimensional ℝ E] in
theorem upper : ∃ B : ℝ, ∀ N : ℝ, 1 ≤ N → ∀ x : Phase E, |par x| ≤ (N^3)⁻¹ →
    M.index N x ≤ B := by
  obtain ⟨C,hC⟩ := M.cr.exists_bound_of_continuous M.sr.continuous
  obtain ⟨D,hD⟩ := M.cc.exists_bound_of_continuous M.sc.continuous
  refine ⟨1+C+D,fun N hn x hx => ?_⟩
  have hb := hx.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hn))
  have hq : |M.Q N (pos x)| ≤ D := by
    unfold Q ripple
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hD _)
  have hh : par x * M.Q N (pos x) ≤ D := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans hq
  exact add_le_add (add_le_add le_rfl ((le_abs_self _).trans (hC _))) hh

omit [FiniteDimensional ℝ E] in
theorem cap : ∃ B : ℝ, ∀ N : ℝ, 1 ≤ N → ∀ x : Phase E, |par x| ≤ (N^3)⁻¹ →
    |M.p N x| ≤ 1 → ‖mom x‖ ≤ B := by
  obtain ⟨B,hB⟩ := M.upper
  refine ⟨B+2,fun N hn x hx hp => ?_⟩
  have h := (le_abs_self _).trans hp
  unfold p at h
  nlinarith [hB N hn x hx,sq_nonneg (‖mom x‖-1/2)]

omit [FiniteDimensional ℝ E] in
theorem mom_le : ‖mom (E:=E)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact (norm_fst_le x.2).trans (norm_snd_le x)

def square (x : Phase E) := ‖mom x‖^2

omit [FiniteDimensional ℝ E] in
theorem square_smooth : ContDiff ℝ ∞ (square (E:=E)) :=
  (contDiff_norm_sq ℝ).comp (mom (E:=E)).contDiff

theorem square_bound (B : ℝ) (n : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x : Phase E, ‖mom x‖ ≤ B →
      ‖iteratedFDeriv ℝ n square x‖ ≤ A := by
  let := FiniteDimensional.proper ℝ E
  have hs : ContDiff ℝ ∞ (fun y : E => ‖y‖^2) := contDiff_norm_sq ℝ
  have hc := (contDiff_infty.mp hs n).continuous_iteratedFDeriv le_rfl
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:E) B).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 A,le_max_left _ _,fun x hx => ?_⟩
  exact (contract hs mom mom_le n x).trans
    ((hA (mom x) (by simpa [Metric.mem_closedBall] using hx)).trans (le_max_right _ _))

#print axioms p
#print axioms upper
#print axioms cap
#print axioms mom_le
#print axioms square
#print axioms square_smooth
#print axioms square_bound
end Model
end Helmholtz.Instability.P1Flow

