import Helmholtz.P1S6FlowJet
import Helmholtz.P1S6Lifted

/-! Lemma 6.3, lines 2513–2555. Class C. Hamilton flow for n=1+r+bχ(z)cos(Nℓz). All mixed initial and parameter derivatives are polynomial in N, uniformly for |b| ≤ N^(-3). -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {J : (E →L[ℝ] ℝ) →L[ℝ] E} {q r : E → ℝ}
    {N C : ℝ} {L n : ℕ} {x : Phase E}

set_option maxHeartbeats 800000 in
theorem hamilton_flow {χ : E → ℝ} {ℓ : E →L[ℝ] ℝ}
    (hj : ‖J‖ ≤ 1) (hl : ‖ℓ‖ ≤ 1)
    (hr : ContDiff ℝ ∞ r) (hrc : HasCompactSupport r)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (T : ℝ) (n : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ d : ℕ, ∀ N : ℝ, 1 ≤ N →
      ∀ φ : ℝ → Phase E → E × E,
      ContDiff ℝ ∞ (Function.uncurry φ) → (∀ y, φ 0 y = project y) →
      (∀ t y, HasDerivAt (fun s => φ s y)
        (velocity J r (ripple ℓ χ N) (par y) (φ t y)) t) →
      ∀ x : Phase E, |par x| ≤ (N^3)⁻¹ → ∀ t ∈ Icc 0 T, ∀ i, 1 ≤ i → i ≤ n →
        ‖iteratedFDeriv ℝ i (φ t) x‖ ≤ A*N^d := by
  obtain ⟨C,hC,hq⟩ := ripple_bound hl hχ hχc (n+2)
  obtain ⟨D,hD,hb⟩ := compact_diff hr hrc (n+2)
  let K := 2 + D + 2*C
  let B := 2 + D + 2^n*C
  have hK : 1 ≤ K := by unfold K;linarith
  have hC' := zero_le_one.trans hC
  have hD' := zero_le_one.trans hD
  have hB : 1 ≤ B := by unfold B;linarith [show 0 ≤ 2^n*C by positivity]
  have hB' := zero_le_one.trans hB
  refine ⟨coeff B K T n,coeff_one hB' K T n,degree (n+3) n,?_⟩
  intro N hN φ hφ hinit hode x hx t ht i hi hi'
  have hs := lifted_smooth hφ N
  have hv := ripple_smooth hχ ℓ N
  have hproj : φ t = project ∘ lifted N φ t := rfl
  rw [hproj]
  have hst : ContDiff ℝ ∞ (lifted N φ t) := hs.comp (contDiff_const.prodMk contDiff_id)
  apply ((project (E:=E)).norm_iteratedFDeriv_comp_left (contDiff_infty.mp hst i).contDiffAt
    (n:=i) (x:=x) le_rfl).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) project_le).trans
  refine flow_jet hs (field_smooth hr hv J N)
    (lifted_equation (zero_lt_one.trans_le hN) hode) hK hB' hN ?_ ?_ ?_ t ht i hi hi'
  · intro j hj'
    rw [lifted_initial hinit]
    exact ((linear_diff (liftB (E:=E) N) j x).trans (lift_le (E:=E) hN)).trans
      ((pow_le_pow_right₀ hN (by omega : 3 ≤ n+3)).trans
        (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hN) _) hB))
  · intro s _
    exact jacobian hj hr hv (lifted_parameter (φ:=φ) hx hN s) hN hC' hD'
      (hb _ (by omega) _) (fun j hj' => hq N hN j (by omega) _)
  · intro s _ j hj'
    exact field_bound hj hr hv (lifted_parameter (φ:=φ) hx hN s) hN hC' hD'
      (n:=n) (L:=n+3) hj' (by omega) (hb _ (by omega) _)
      (fun l hl' => hq N hN l (by omega) _)

#print axioms hamilton_flow
end Helmholtz.Instability.P1Flow

