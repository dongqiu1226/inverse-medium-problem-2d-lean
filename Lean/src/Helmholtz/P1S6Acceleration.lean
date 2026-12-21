import Helmholtz.P1S6Coordinates

/-! Lemma 6.3, lines 2513–2555. Class C. Uniform derivative bounds on the force in the α=N^3 b coordinates. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {J : (E →L[ℝ] ℝ) →L[ℝ] E} {q r : E → ℝ}
    {N C : ℝ} {L n : ℕ} {x : Phase E}

def force (J : (E →L[ℝ] ℝ) →L[ℝ] E) (q : E → ℝ) : Phase E → Phase E :=
  inject J ∘ fderiv ℝ q ∘ pos

def scaled (J : (E →L[ℝ] ℝ) →L[ℝ] E) (q : E → ℝ) (N : ℝ) (x : Phase E) :=
  (N^3)⁻¹ • force J q x

def drive (J : (E →L[ℝ] ℝ) →L[ℝ] E) (q : E → ℝ) (N : ℝ) (x : Phase E) :=
  par x • scaled J q N x

theorem force_smooth (hq : ContDiff ℝ ∞ q) (J : (E →L[ℝ] ℝ) →L[ℝ] E) :
    ContDiff ℝ ∞ (force J q) :=
  (inject J).contDiff.comp ((contDiff_infty_iff_fderiv.mp hq).2.comp (pos (E:=E)).contDiff)

theorem scaled_smooth (hq : ContDiff ℝ ∞ q) (J : (E →L[ℝ] ℝ) →L[ℝ] E) (N : ℝ) :
    ContDiff ℝ ∞ (scaled J q N) :=
  (contDiff_const (c := (N^3)⁻¹)).smul (force_smooth hq J)

theorem drive_smooth (hq : ContDiff ℝ ∞ q) (J : (E →L[ℝ] ℝ) →L[ℝ] E) (N : ℝ) :
    ContDiff ℝ ∞ (drive J q N) :=
  (par (E:=E)).contDiff.smul (scaled_smooth hq J N)

theorem force_bound (hj : ‖J‖ ≤ 1) (hq : ContDiff ℝ ∞ q) (n : ℕ) (x : Phase E) :
    ‖iteratedFDeriv ℝ n (force J q) x‖ ≤ ‖iteratedFDeriv ℝ (n+1) q (pos x)‖ := by
  have hd := (contDiff_infty_iff_fderiv.mp hq).2
  have he := (contDiff_infty.mp (hd.comp (pos (E:=E)).contDiff) n).contDiffAt (x:=x)
  refine ((inject J).norm_iteratedFDeriv_comp_left he (n:=n) le_rfl).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (inject_le hj)).trans ?_
  exact (contract hd pos pos_le n x).trans_eq norm_iteratedFDeriv_fderiv

theorem scaled_bound (hj : ‖J‖ ≤ 1) (hq : ContDiff ℝ ∞ q)
    (hN : 1 ≤ N) (hC : 0 ≤ C) (hn : n+1 ≤ L+3)
    (hb : ‖iteratedFDeriv ℝ (n+1) q (pos x)‖ ≤ C*N^(n+1)) :
    ‖iteratedFDeriv ℝ n (scaled J q N) x‖ ≤ C*N^L := by
  have h := (contDiff_infty.mp (force_smooth hq J) n)
  have hp := zero_lt_one.trans_le hN
  unfold scaled
  rw [iteratedFDeriv_const_smul_apply' h.contDiffAt,norm_smul,Real.norm_of_nonneg (by positivity)]
  rw [inv_mul_le_iff₀ (by positivity : 0 < N^3)]
  exact (force_bound hj hq n x).trans (hb.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hN hn) hC).trans_eq (by rw [pow_add];ring)))

set_option maxHeartbeats 480000 in
theorem drive_bound (hj : ‖J‖ ≤ 1) (hq : ContDiff ℝ ∞ q) (hx : |par x| ≤ 1)
    (hN : 1 ≤ N) (hC : 0 ≤ C) (hn : n+1 ≤ L+3)
    (hb : ∀ j ≤ n+1, ‖iteratedFDeriv ℝ j q (pos x)‖ ≤ C*N^j) :
    ‖iteratedFDeriv ℝ n (drive J q N) x‖ ≤ 2^n*(C*N^L) := by
  have hp : ∀ j ≤ n, ‖iteratedFDeriv ℝ j par x‖ ≤ 1 := by
    rintro (_|j) _
    · rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
      exact hx
    exact (linear_diff (par (E:=E)) j x).trans par_le
  have hs (j : ℕ) (hj' : j ≤ n) : ‖iteratedFDeriv ℝ j (scaled J q N) x‖ ≤ C*N^L :=
    scaled_bound hj hq hN hC (by omega) (hb _ (by omega))
  have h := smul_bound (par (E:=E)).contDiff (scaled_smooth hq J N) hp hs
  rw [mul_one] at h
  exact h

#print axioms force
#print axioms scaled
#print axioms drive
#print axioms force_smooth
#print axioms scaled_smooth
#print axioms drive_smooth
#print axioms force_bound
#print axioms scaled_bound
#print axioms drive_bound
end Helmholtz.Instability.P1Flow

