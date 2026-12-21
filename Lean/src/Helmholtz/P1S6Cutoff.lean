import Helmholtz.P1S6Mixed

/-! Section 6. Application of the outer estimate to the derivatives of a vertical cutoff. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {ψ χ : ℝ → ℂ} {w : ℝ × ℝ → ℂ} {X A q ξ M B : ℝ}

theorem Patch.travel_dx (hw : Patch w) (t : ℝ) : dx (travel t w) = travel t (dx w) := by
  funext z
  have h := (shift_deriv (hw.lineX z.2).smooth t z.1).deriv
  rw [hw.derivX] at h
  simp only [add_comm t] at h
  exact (congrFun ((hw.travel_patch t).derivX z.2) z.1).symm.trans h

theorem Patch.travel_dy (hw : Patch w) (t : ℝ) : dy (travel t w) = travel t (dy w) := by
  funext z
  exact (congrFun ((hw.travel_patch t).derivY z.1) z.2).symm.trans
    (congrFun (hw.derivY (z.1+t)) z.2)

theorem Patch.travel_helm (hw : Patch w) (t q : ℝ) :
    travel t (helm q w) = helm q (travel t w) := by
  rw [hw.helm_eq,(hw.travel_patch t).helm_eq,hw.travel_dx,hw.px.travel_dx,
    hw.travel_dy,hw.py.travel_dy]
  rfl

theorem travel_mask (t : ℝ) (χ : ℝ → ℂ) (w : ℝ × ℝ → ℂ) :
    travel t (mask χ w) = mask χ (travel t w) := rfl

theorem jet_jet (ψ : ℝ → ℂ) (i j : ℕ) : jet (jet ψ i) j = jet ψ (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [jet, ih]; rfl

theorem Patch.cutoff_residual (N : ℕ) (hw : Patch w) (hψ : Test ψ) (hχ : Test χ)
    (hX : 1 ≤ X) (hA : 0 ≤ A) (hξ : ξ^2 ≤ A * X)
    (he : Elliptic q ξ X (tsupport (deriv χ))) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hp : ∀ j l, j+l ≤ 2*N+2 → mass (row ξ (jet ψ j) (mask (jet χ l) (helm q w))) ≤ B)
    (hb : ∀ j l, j+l ≤ 2*N+2 → energy X (row ξ (jet ψ j) (mask (jet χ l) w)) ≤ M) :
    X^N * mass (row ξ ψ (helm q (mask χ w))) ≤
      4 * (X^N * B) + 18 * ((90+16*A)^N * (X^N * B + M)) := by
  have hh (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 2) :
      X^N * energy X (row ξ ψ (mask (jet χ r) w)) ≤ (90+16*A)^N * (X^N * B + M) := by
    have hu : Elliptic q ξ X (tsupport (jet χ r)) := by
      have hv := jet_support (jet χ 1) (r-1)
      rw [jet_jet,show 1+(r-1) = r by omega] at hv
      exact fun y hy => he y (hv hy)
    apply hw.outer_iterate N hψ (hχ.jet_test r) hX hA hξ hu hB hM
    · intro j l h
      rw [jet_jet]
      exact hp _ _ (by omega)
    · intro j l h
      rw [jet_jet]
      exact hb _ _ (by omega)
  have h₁ := hh 1 (by decide) (by decide)
  have h₂ := hh 2 (by decide) (by decide)
  have hx := pow_nonneg (show 0 ≤ X by linarith) N
  have ht := mul_le_mul_of_nonneg_left (hw.mask_mass hψ hχ q ξ hX) hx
  have hu := mul_le_mul_of_nonneg_left (hp 0 0 (by omega)) hx
  simp only [jet] at h₁ h₂ hu
  linarith

#print axioms Patch.travel_dx
#print axioms Patch.travel_dy
#print axioms Patch.travel_helm
#print axioms travel_mask
#print axioms jet_jet
#print axioms Patch.cutoff_residual
end Helmholtz.Instability.P1Strip
