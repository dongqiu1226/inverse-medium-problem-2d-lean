import Helmholtz.P1S6FourierSupport

/-! Lemma 6.2, lines 2310–2332. Class C. A finite momentum ball without wavefronts gives rapid Fourier control in a single fixed spatial neighborhood. The cutoff and the rate are selected after this neighborhood. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone


variable {t : ℕ → ℝ} {u : ℕ → Waves area} {x : ℂ} {A : Op ℂ LocalOp}

def UniformWindow (t : ℕ → ℝ) (u : ℕ → Waves area) (x : ℂ) (S : Set ℂ) :=
  ∃ r : ℝ, 0 < r ∧ ∀ φ : C(ℂ,ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Function.support φ ⊆ Metric.ball x r →
    ∀ d : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ ξ ∈ S, ‖sample φ (t i) ξ (u i)‖ ≤ C * t i ^ d

theorem uniform_window (ht : ∀ i, 0 < t i) (ha : StrictAnti t) (hl : Tendsto t atTop (𝓝 0))
    (hL : Localization A) (hu : Moderate t u) (hd : ‖x‖ < 4)
    {S : Set ℂ} (hc : IsCompact S) (hp : ∀ ξ ∈ S, (x,ξ) ∉ WF A t u) :
    UniformWindow t u x S := by
  refine hc.induction_on (p:=UniformWindow t u x) ?_ ?_ ?_ ?_
  · exact ⟨1,zero_lt_one,fun _ _ _ _ _ => ⟨0,Eventually.of_forall fun _ _ h => False.elim h⟩⟩
  · rintro T U htu ⟨r,hr,h⟩
    refine ⟨r,hr,fun φ hφ hφ' hs d => ?_⟩
    obtain ⟨C,hC⟩ := h φ hφ hφ' hs d
    exact ⟨C,hC.mono fun i hi ξ hξ => hi ξ (htu hξ)⟩
  · rintro T U ⟨r,hr,h⟩ ⟨s,hs,h'⟩
    refine ⟨min r s,lt_min hr hs,fun φ hφ hc' hφ' d => ?_⟩
    obtain ⟨C,hC⟩ := h φ hφ hc' (hφ'.trans (Metric.ball_subset_ball (min_le_left _ _))) d
    obtain ⟨D,hD⟩ := h' φ hφ hc' (hφ'.trans (Metric.ball_subset_ball (min_le_right _ _))) d
    refine ⟨max C D,?_⟩
    filter_upwards [hC,hD] with i hi hj
    intro ξ hξ
    rcases hξ with hh|hh
    · exact (hi ξ hh).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (ht i).le _))
    exact (hj ξ hh).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (ht i).le _))
  intro ξ hξ
  obtain ⟨r,hr,h⟩ := (hL t ht ha hl _ hu (x,ξ) hd).mp (hp _ hξ)
  exact ⟨Metric.ball ξ r,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr),r,hr,h⟩


#print axioms UniformWindow
#print axioms uniform_window
end Cone
end Helmholtz.Instability.P1HS

