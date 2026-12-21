import Helmholtz.P1S6Acceleration

/-! Lemma 6.3, lines 2513–2555. Class C. The enlarged Hamiltonian vector field has uniformly bounded Jacobian. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {J : (E →L[ℝ] ℝ) →L[ℝ] E} {q r : E → ℝ}
    {N C : ℝ} {L n : ℕ} {x : Phase E}

def field (J : (E →L[ℝ] ℝ) →L[ℝ] E) (r q : E → ℝ) (N : ℝ) (x : Phase E) :=
  kinetic x + force J r x + drive J q N x

theorem field_smooth (hr : ContDiff ℝ ∞ r) (hq : ContDiff ℝ ∞ q)
    (J : (E →L[ℝ] ℝ) →L[ℝ] E) (N : ℝ) : ContDiff ℝ ∞ (field J r q N) :=
  ((kinetic (E:=E)).contDiff.add (force_smooth hr J)).add (drive_smooth hq J N)

theorem field_bound {D : ℝ} {i : ℕ} (hj : ‖J‖ ≤ 1) (hr : ContDiff ℝ ∞ r)
    (hq : ContDiff ℝ ∞ q) (hx : |par x| ≤ 1) (hN : 1 ≤ N) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hi : i+1 ≤ n) (hn : n+1 ≤ L+3)
    (ha : ‖iteratedFDeriv ℝ (i+2) r (pos x)‖ ≤ D)
    (hb : ∀ j ≤ n+1, ‖iteratedFDeriv ℝ j q (pos x)‖ ≤ C*N^j) :
    ‖iteratedFDeriv ℝ (i+1) (field J r q N) x‖ ≤ (2+D+2^n*C)*N^L := by
  have hk := (linear_diff (kinetic (E:=E)) i x).trans kinetic_le
  have hf := (force_bound hj hr (i+1) x).trans ha
  have hd := drive_bound (n:=i+1) (L:=L) hj hq hx hN hC (by omega)
    (fun j hj' => hb j (by omega))
  have h := add_bound (kinetic (E:=E)).contDiff (force_smooth hr J) hk hf
  apply (add_bound ((kinetic (E:=E)).contDiff.add (force_smooth hr J)) (drive_smooth hq J N) h hd).trans
  rw [add_mul _ _ (N^L),mul_assoc _ C]
  exact add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hN))
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi)
      (mul_nonneg hC (pow_nonneg (zero_le_one.trans hN) _)))

theorem jacobian {D : ℝ} (hj : ‖J‖ ≤ 1) (hr : ContDiff ℝ ∞ r)
    (hq : ContDiff ℝ ∞ q) (hx : |par x| ≤ 1) (hN : 1 ≤ N) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ha : ‖iteratedFDeriv ℝ 2 r (pos x)‖ ≤ D)
    (hb : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j q (pos x)‖ ≤ C*N^j) :
    ‖fderiv ℝ (field J r q N) x‖ ≤ 2+D+2*C := by
  have h := field_bound (n:=1) (i:=0) (L:=0) hj hr hq hx hN hC hD le_rfl
    (by norm_num) ha hb
  rw [show (0:ℕ)+1=1 by rfl,norm_iteratedFDeriv_one,pow_zero,pow_one,mul_one] at h
  exact h

#print axioms field
#print axioms field_smooth
#print axioms field_bound
#print axioms jacobian
end Helmholtz.Instability.P1Flow

