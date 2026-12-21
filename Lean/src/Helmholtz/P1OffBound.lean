import Helmholtz.P1OffSeries
import Mathlib.Tactic.Ring

/-! Section 6, lines 2378–2388, C. Quantitative odd coefficient
estimate from the separate local commutator and Green identities. -/
noncomputable section
namespace Helmholtz.Instability.P1Off

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (P : X →ₗ[ℝ] X) (G Q : X →L[ℝ] X) (B L : ℕ → X →ₗ[ℝ] X)
  (u : X) (C : X →L[ℝ] Y) {K ε : ℝ}

theorem one_loss (hK : 1 ≤ K) (hC : ‖C‖ ≤ K) (hQ : ‖C.comp Q‖ ≤ K)
    {x w v : X} {H : ℝ} (hh : 0 ≤ H) (n : ℕ) (he : ‖v-Q w‖ ≤ H)
    (hx : ‖x-w‖ ≤ n*K^n*H) :
    ‖C (Q x) - C v‖ ≤ ((n:ℝ)+1)*K^(n+1)*H := by
  have hk := zero_le_one.trans hK
  have a := (C.comp Q).le_opNorm (x-w)
  have b := C.le_opNorm (v-Q w)
  have hid : C (Q x) - C v = (C.comp Q) (x-w) - C (v-Q w) := by
    rw [ContinuousLinearMap.comp_apply,map_sub,map_sub,map_sub]
    abel
  rw [hid]
  refine (norm_sub_le _ _).trans ((add_le_add
    (a.trans (mul_le_mul hQ hx (norm_nonneg _) hk))
    (b.trans (mul_le_mul hC he (norm_nonneg _) hk))).trans ?_)
  have hpow := mul_le_mul_of_nonneg_left (one_le_pow₀ hK (n := n)) (mul_nonneg hk hh)
  rw [pow_succ]
  linarith

theorem odd_bound (hK : 1 ≤ K) (hε : 0 ≤ ε) (h₀ : ∀ x, B 0 x = x)
    (hl : ∀ i, i%2=0 → ∀ x, L i x = 0)
    (h₁ : ‖G‖ ≤ K) (h₂ : ‖G.comp Q‖ ≤ K)
    (h₃ : ‖C‖ ≤ K) (h₄ : ‖C.comp Q‖ ≤ K) (n : ℕ) (ho : (n+1)%2=1)
    (hG : ∀ j ≤ n, P (G (source G L u j)) = source G L u j)
    {η : ℝ} (hη : 0 ≤ η) (hcut : ∀ j ≤ n, ‖B (j+1) (P u)‖ ≤ η)
    (hout : ∀ j ≤ n, ∀ x, G (P (B (j+1) x)) = B (j+1) x)
    (hgreen : ∀ j ≤ n, ∀ x, C (P (B (j+1) x)) = 0)
    (he : ∀ j ≤ n, ∀ i ≤ j, ‖defect P Q B L i (series G L u (j-i))‖ ≤ ε) :
    ‖C (Q (((G.comp Q)^n) u))‖ ≤ ((n:ℝ)+1)*K^(n+1)*(((n:ℝ)+1)*ε + η) := by
  let w := field B (series G L u)
  let H := ((n:ℝ)+1)*ε + η
  have hh : 0 ≤ H := by unfold H; positivity
  have herr (j : ℕ) (hj : j ≤ n) : ‖P (w (j+1)) - Q (w j)‖ ≤ H := by
    refine (recurrence P G Q B L u h₀ j (fun k hk => hG k (hk.trans hj))
      (hcut j hj) (he j hj)).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hj) _) hε) le_rfl
  have hstep (j : ℕ) (hj : j ≤ n) : ‖((G.comp Q)^j) u - w j‖ ≤ j*K^j*H := by
    induction j with
    | zero => simp [w,field,h₀,series_zero]
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      have a := one_loss Q G hK h₁ h₂ hh j (herr j hj') (ih hj')
      have hw : G (P (w (j+1))) = w (j+1) :=
        outgoing P G B L u h₀ j (hG j hj') (fun i hi => hout i (hi.trans hj'))
      rw [hw] at a
      rw [pow_succ',Nat.cast_succ]
      exact a
  have h := one_loss Q C hK h₃ h₄ hh n (herr n le_rfl) (hstep n le_rfl)
  have hc : C (P (w (n+1))) = 0 := compact_test P G B L u C h₀ hl n ho hgreen
  rw [hc,sub_zero] at h
  exact h

#print axioms one_loss
#print axioms odd_bound
end Helmholtz.Instability.P1Off
