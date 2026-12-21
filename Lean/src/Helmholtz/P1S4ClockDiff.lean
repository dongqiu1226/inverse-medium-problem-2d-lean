import Helmholtz.P1S4ClockFactor
import Helmholtz.P1S4OrbitCost

/-! Lemma 4.4, C. First apply the fixed profile and then
the bounded clock. The only time growth charged by Duhamel is
quadratic. The estimates involve free orbits exclusively. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Evolution Helmholtz.P1S4Profile
open scoped Real SchwartzMap
namespace Helmholtz.P1S4Resolvent

variable {p : Plane} {m n : Plane → ℝ} {h c C : ℝ} {f : State} {D E : ℝ}
variable {χ : ℝ → ℝ} {q g : 𝓢(ℝ,ℂ)}
variable (L : Model m h c C) (N : Model n h c C)

def evolved (q g : 𝓢(ℝ,ℂ)) (s : ℝ) (u : State) :=
  wave (P1S4Evolution.smooth N.J q) s (P1S4Evolution.smooth N.J g u)

set_option maxHeartbeats 650000 in
theorem Model.clock_diff (H : Clock χ q g)
    (hf : Orbit N p f D)
    (hg : ∀ t : ℝ, Orbit N p (evolved N q g t f) (D*(1+‖t‖)))
    (hd : 0 ≤ D) (he : 0 ≤ E) (hm : ∀ x, |m x-n x| ≤ E*‖x-p‖) (s : ℝ) :
    ‖evolved L q g s f - evolved N q g s f‖ ≤
      (price g + price q) * (bulkCost c C * E) * D * (1+‖s‖)^2 := by
  have hb := bulk_nonneg L.lower C
  have hg' := price_nonneg g
  have hq := price_nonneg q
  have h₁ : ‖evolved L q g s f - wave (P1S4Evolution.smooth L.J q) s (P1S4Evolution.smooth N.J g f)‖ ≤
      price g * (bulkCost c C * E) * D := by
    unfold evolved
    rw [norm_sub_rev,← map_sub]
    exact ((wave (P1S4Evolution.smooth L.J q) s).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (wave_norm (H.self L.adjoint) s)).trans
        (L.smooth_diff N g hf hd he hm))
  have h₂ : ‖evolved N q g s f - wave (P1S4Evolution.smooth L.J q) s (P1S4Evolution.smooth N.J g f)‖ ≤
      price q * (bulkCost c C * E) * D * (1+‖s‖)^2 := by
    apply duhamel (H.self L.adjoint) _ _ (by positivity) hd
    intro t
    rw [sub_apply]
    exact (L.smooth_diff N q (hg t) (by positivity) he hm).trans_eq (by ring)
  rw [norm_sub_rev] at h₂
  refine (norm_sub_le_norm_sub_add_norm_sub _ (wave (P1S4Evolution.smooth L.J q) s (P1S4Evolution.smooth N.J g f)) _).trans ?_
  have hs : 1 ≤ (1+‖s‖)^2 := by nlinarith [norm_nonneg s]
  exact (add_le_add (h₁.trans (le_mul_of_one_le_right (by positivity) hs)) h₂).trans_eq
    (by ring)

#print axioms Model.clock_diff
end Helmholtz.P1S4Resolvent
end
