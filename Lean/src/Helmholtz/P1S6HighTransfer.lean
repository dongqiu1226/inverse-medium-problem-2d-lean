import Helmholtz.P1S6DerivativeBound
import Helmholtz.P1S6OnShell

/-! Lemma 6.3, lines 2513–2555. Class C. Uniform high-frequency reduction. Only the undifferentiated annular compositions, the physical domain identities, the Herglotz bound and a coarse derivative bound appear. No derivative of the composition defect is required. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
open Complex Difference

variable (e : OrthonormalBasis (Fin 2) ℝ E) (A : Op E (Act V)) (P D : CompOp E (Act V))
  (pair : V →L[ℝ] V →L[ℝ] H)

theorem transfer_high (bg : M.Background)
    (hl : LeftEstimate e A P) (hr : RightEstimate e A D) (hz : ZeroEstimate A)
    {B C W : ℝ} (hb : 0 < B) (hc : 0 < C) (hw : 0 < W) (m L : ℕ) :
    ∃ S T K : ℝ, 1 ≤ S ∧ 0 < T ∧ 0 < K ∧ ∃ Z : ℕ, ∀ x : Regime,
    S ≤ x.N → x.h ≤ 1 → x.h ≤ T → ∀ (f : ℝ → H) (v s : ℝ → V)
      (U : V) (J : Act V) (Y : ℝ → Act V),
    (∀ u w, ‖pair u w‖ ≤ ‖u‖ * ‖w‖) →
    ‖U‖ ≤ W → (∀ w, ‖pair U w‖ ≤ W*x.h⁻¹^(-(1/2:ℝ))*‖w‖) →
    (∀ i < m+1, ∀ u, |u| ≤ (x.N^3)⁻¹ → DifferentiableAt ℝ (iteratedDeriv i f) u) →
    (∀ u, |u| ≤ (x.N^3)⁻¹ → ‖iteratedDeriv (m+1) f u‖ ≤ B*x.h⁻¹^(m+5)) →
    (∀ u, |u| ≤ (x.N^3)⁻¹ → f u = x.h⁻¹^2 • pair (v u) (M.signal A x (v u))) →
    (∀ u, |u| ≤ (x.N^3)⁻¹ → v u = U + J (s u)) →
    (∀ u, |u| ≤ (x.N^3)⁻¹ → ‖v u‖ ≤ W*x.h⁻¹ ∧ ‖s u‖ ≤ W*x.h⁻¹) →
    (∀ u, ∀ hu : |u| ≤ (x.N^3)⁻¹, M.OnShell lee e A P D pair (atParam x u hu) (depth m) (v u)) →
    (∀ u, |u| ≤ (x.N^3)⁻¹ → ∀ a d, pair a (M.incomingAt lee e A (depth m) x u d) =
      pair (Y u a) d) →
    (∀ u, |u| ≤ (x.N^3)⁻¹ → ‖(M.incomingAt lee e A (depth m) x u).comp J‖ ≤
      C*x.h^(depth m)*x.N^L ∧ ‖(Y u).comp J‖ ≤ C*x.h^(depth m)*x.N^L) →
    ‖iteratedDeriv m f x.b‖ ≤ K*x.h⁻¹^(3/2:ℝ)*x.N^Z := by
  obtain ⟨S,hS,h⟩ := M.admissible bg
  obtain ⟨T₁,C₁,hT₁,hC₁,L₁,h₁⟩ := M.remainder_rate lee e A P D hl hr (depth m)
  obtain ⟨T₂,C₂,hT₂,hC₂,L₂,h₂⟩ := M.incoming_rate lee e A hz (depth m) m
  refine ⟨S,min T₁ T₂,W^2*C₂+3*(C+C₁)*W^2*cost m+B,hS,lt_min hT₁ hT₂,
    by unfold Difference.cost;positivity,L₂+(3*m+(L+L₁)),?_⟩
  intro x hn hh ht f v s U J Y hp hu ho hd he hf hs hv hy ha hj
  obtain ⟨ht₁,ht₂⟩ := le_min_iff.mp ht
  have hk := (one_le_inv₀ x.hp).mpr hh
  have hU := hu.trans (le_mul_of_one_le_right hw.le hk)
  have hi := h₂ x ht₂
  rw [pow_zero,mul_one] at hi
  refine derivative_bound (x:=x) (m:=m) (L:=L+L₁) hh hb.le
    (show 0 ≤ 3*(C+C₁)*W^2 by positivity) (sq_nonneg W) hC₂.le f
    (M.incomingAt lee e A (depth m) x) (sandwich pair x.h⁻¹ U) hd he ?_
    (sandwich_bound pair (inv_pos.mpr x.hp) hw.le hu ho) hi
  intro u hu'
  rw [hf u hu']
  have hm : M.Admissible x.N u := h _ hn u (by linarith [abs_nonneg u])
  have hx := x.hp
  have hN := zero_lt_one.trans_le x.hn
  have hlow : C*x.h^(depth m)*x.N^L ≤ (C+C₁)*x.h^(depth m)*x.N^(L+L₁) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁.le) (by positivity))
      (pow_le_pow_right₀ x.hn (by omega)) (by positivity) (by positivity)
  have hupp : C₁*x.h^(depth m)*x.N^L₁ ≤ (C+C₁)*x.h^(depth m)*x.N^(L+L₁) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc.le) (by positivity))
      (pow_le_pow_right₀ x.hn (by omega)) (by positivity) (by positivity)
  exact M.point_error lee e A P D pair (x:=atParam x u hu') (m:=m) (L:=L+L₁)
    J (Y u) hw.le (add_nonneg hc.le hC₁.le) hp hm (hy u hu') (hs u hu') (ha u hu')
    hU (hv u hu').1 (hv u hu').2 ((h₁ (atParam x u hu') ht₁).trans hupp)
    ((hj u hu').1.trans hlow) ((hj u hu').2.trans hlow)


#print axioms transfer_high
end Model
end Helmholtz.Instability.P1Flow

