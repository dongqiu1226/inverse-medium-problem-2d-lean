import Helmholtz.P1S6CompactSpectrum
import Helmholtz.P1S6IMSEnergy

/-! Lemma 6.2, lines 2310–2332. Class C. Nested compact spatial cutoffs gain a full power of h at every step. The initial polynomial loss is fixed throughout the induction. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone


open TestSpace Real
variable (M : Model ℂ) {t : ℕ → ℝ} {u g : ℕ → Waves area} {D : Set ℂ} {x : ℂ}

theorem scale_step {t X Y A B C : ℝ} {d j : ℕ} (ht : 0 < t) (ht' : t ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX : t * X ≤ A * t^(j+2) + t^2 * B * Y) (hY : t^d * Y ≤ C * t^j) :
    t^d * X ≤ (A+B*C)*t^(j+1) := by
  apply le_of_mul_le_mul_left _ ht
  calc
    _ = t^d * (t*X) := by ring
    _ ≤ t^d * (A * t^(j+2) + t^2 * B * Y) := mul_le_mul_of_nonneg_left hX (by positivity)
    _ = t^d * (A*t^(j+2)) + t^2 * B * (t^d*Y) := by ring
    _ ≤ A*t^(j+2) + t^2 * B * (C*t^j) := add_le_add
      (mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht.le ht'))
      (mul_le_mul_of_nonneg_left hY (by positivity))
    _ = _ := by ring

theorem energy_iteration (bg : M.Background)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1) (hm : Moderate t u)
    (he : ∀ i, Weak insertTest (freeDifferential (t i)) (baseOp area coordinates M) (u i) (g i))
    (hr : InteriorRegularity) (hg : GreenTesting) (hp : GradientPlancherel)
    (hd : IsOpen D) (hc : closure D ⊆ Metric.ball (0:ℂ) 4) (hx : x ∈ D)
    (hz : ∀ i, ∀ᵐ z ∂area, coordinates z ∈ D → g i z = 0)
    (hwin : UniformWindow t u x freqBall) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ φ : C(ℂ,ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.closedBall x ρ → Negligible t (fun i => spatial φ (u i)) := by
  obtain ⟨r,hr₀,hw⟩ := hwin
  obtain ⟨s,hs,hs'⟩ := Metric.isOpen_iff.mp hd x hx
  let R := min r s
  have hR : 0 < R := lt_min hr₀ hs
  obtain ⟨d,E,hE,hU⟩ := hm
  have gain (j : ℕ) : ∀ ρ : ℝ, 0 < ρ → ρ < R → ∀ φ : C(ℂ,ℝ), ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ Metric.closedBall x ρ →
      ∃ C : ℝ, ∀ᶠ i in atTop, t i^d * ‖spatial φ (u i)‖ ≤ C * t i^j := by
    induction j with
    | zero =>
      intro ρ _ _ φ _ _ _
      refine ⟨‖spatial φ‖*E,?_⟩
      filter_upwards [hU] with i hi
      have hpos := ht i
      have hu := ((spatial φ).le_opNorm (u i)).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left hu (pow_nonneg hpos.le _)).trans_eq (by field_simp)
    | succ j ih =>
      intro ρ hρ hρ' φ hφ hφ' hφs
      obtain ⟨ψ,hψ,hψ',hψs,hψ₀⟩ := bigger_bump hρ hρ' x
      obtain ⟨C,hC⟩ := ih ((ρ+R)/2) (by positivity) (by linarith) ψ hψ hψ' hψs
      have hh := hφs.trans (Metric.closedBall_subset_ball hρ')
      have hφr : Function.support φ ⊆ Metric.ball x r :=
        subset_tsupport _ |>.trans (hh.trans (Metric.ball_subset_ball (min_le_left _ _)))
      have hφD : tsupport φ ⊆ D :=
        hh.trans ((Metric.ball_subset_ball (min_le_right _ _)).trans hs')
      obtain ⟨K,hK⟩ := hw φ hφ hφ' hφr (j+2)
      let B := ‖spatial (derivCut φ hφ 1)‖ + ‖spatial (derivCut φ hφ Complex.I)‖
      let A := 2 * √(volume.real freqBall) * |K|
      refine ⟨A+B*C,?_⟩
      filter_upwards [hC,hK] with i hi hj
      have ht₀ := ht i
      have hp' : errorSize φ hφ (u i) ≤ B * ‖spatial ψ (u i)‖ := by
        rw [errorSize,← gradient_cut hφ hφs hψ₀ 1,← gradient_cut hφ hφs hψ₀ Complex.I]
        unfold B
        rw [add_mul]
        exact add_le_add ((spatial _).le_opNorm _) ((spatial _).le_opNorm _)
      have h₁ := cutoff_energy M bg ht₀ (he i) hr hg hp hd hc (hz i) hφ hφD
        (by positivity : 0 ≤ |K| * t i ^ (j+2))
        (fun ξ hξ => (hj ξ hξ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
      apply scale_step ht₀ (ht' i) (by unfold A; positivity) (by unfold B; positivity) _ hi
      exact h₁.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hp' (sq_nonneg _))).trans_eq
        (by unfold A; ring))
  refine ⟨R/2,half_pos hR,fun φ hφ hc' hφs j => ?_⟩
  obtain ⟨C,hC⟩ := gain (j+d) (R/2) (half_pos hR) (half_lt_self hR) φ hφ hc' hφs
  refine ⟨C,?_⟩
  filter_upwards [hC] with i hi
  rw [pow_add,← mul_assoc,mul_comm (C * t i ^ j) (t i ^ d)] at hi
  exact le_of_mul_le_mul_left hi (pow_pos (ht i) _)


#print axioms scale_step
#print axioms energy_iteration
end Cone
end Helmholtz.Instability.P1HS

