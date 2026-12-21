import NextB2ScaleSolve

/-! Obtain the exponents 2/3 and 1/2 directly from the stated
compactness assumptions. Taking the scale down to zero also
covers a vanishing L² error without division by the error. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Scales
open Helmholtz.Data Helmholtz.Interfaces
open MeasureTheory Filter Set Metric
open scoped Topology
set_option maxHeartbeats 2700000

variable {a b : Medium} {S : Set Medium} {h M C : ℝ}

theorem close_scale (p : Prior (perturbE a b) M) (hh : 0 ≤ h) (hx : energyError a b = h^6) :
    jetNorm (perturbE a b) 0 ≤ cost M*h^5 ∧
    jetNorm (perturbE a b) 1 ≤ cost M*h^4 ∧
    jetNorm (perturbE a b) 2 ≤ cost M*h^3 := by
  have hl (j : ℕ) : Tendsto (fun y : ℝ => cost M*y^j) (𝓝[>] h) (𝓝 (cost M*h^j)) :=
    (continuous_const.mul (continuous_id.pow j)).continuousWithinAt
  have he : ∀ᶠ y in 𝓝[>] h, 0 < y ∧ energyError a b ≤ y^6 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ⟨hh.trans_lt hy,hx.le.trans (pow_le_pow_left₀ hh (le_of_lt hy) 6)⟩
  exact ⟨ge_of_tendsto (hl 5) (he.mono fun y hy => (scaled p hy.1 hy.2).1),
    ge_of_tendsto (hl 4) (he.mono fun y hy => (scaled p hy.1 hy.2).2.1),
    ge_of_tendsto (hl 3) (he.mono fun y hy => (scaled p hy.1 hy.2).2.2)⟩

theorem at_error (p : Prior (perturbE a b) M) (hx : energyError a b ≤ 1)
    (hC : cost M ≤ C) : InterpolatedE (perturbE a b)
      (firstPriceE C (energyError a b)) (secondPriceE C (energyError a b)) := by
  let X := energyError a b
  have hp : 0 ≤ X := norm_nonneg _
  let t := X^((1:ℝ)/6)
  have ht : 0 ≤ t := Real.rpow_nonneg hp _
  have hq : t ≤ 1 := Real.rpow_le_one hp hx (by norm_num)
  have h₆ : energyError a b = t^6 := by
    unfold t
    rw [← Real.rpow_mul_natCast hp]
    norm_num [X]
  have h₄ : firstPriceE C (energyError a b) = C*t^4 := by
    unfold t firstPriceE
    rw [← Real.rpow_mul_natCast hp]
    norm_num [X]
  have h₃ : secondPriceE C (energyError a b) = C*t^3 := by
    unfold t secondPriceE
    rw [← Real.rpow_mul_natCast hp]
    norm_num [X]
  obtain ⟨h₀,h₁,h₂⟩ := close_scale p ht h₆
  have hK := (cost_pos p.nonneg).le
  have hc := hK.trans hC
  have hi : jetNorm (perturbE a b) 1 ≤ C*t^4 :=
    h₁.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  rw [h₄,h₃]
  refine ⟨by positivity,by positivity,?_,?_,?_,?_⟩
  · intro x
    rw [← Real.norm_eq_abs,← norm_iteratedFDeriv_zero (𝕜:=ℝ)]
    exact (p.point (by decide) x).trans (h₀.trans
      (mul_le_mul hC (pow_le_pow_of_le_one ht hq (by decide : 4 ≤ 5)) (by positivity) hc))
  · intro x
    rw [← norm_iteratedFDeriv_one]
    exact (p.point (by decide) x).trans hi
  · intro x y
    rw [← Real.norm_eq_abs]
    exact (p.low x y).trans (mul_le_mul_of_nonneg_right
      (hi.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ht hq (by decide : 3 ≤ 4)) hc)) (norm_nonneg _))
  intro x y
  exact (p.next x y).trans (mul_le_mul_of_nonneg_right
    (h₂.trans (mul_le_mul_of_nonneg_right hC (by positivity))) (norm_nonneg _))

theorem family (hs : SimpleFamily S) :
    ∃ P : ℝ, 0 < P ∧ ∀ C ≥ P, ∀ a ∈ S, ∀ b ∈ S, energyError a b ≤ 1 →
      InterpolatedE (perturbE a b)
        (firstPriceE C (energyError a b)) (secondPriceE C (energyError a b)) := by
  obtain ⟨M,hm,hm'⟩ := uniform hs
  exact ⟨cost M,cost_pos hm,fun _ hc _ ha _ hb hx => at_error (hm' _ ha _ hb) hx hc⟩

end Helmholtz.Simple.Upper.HalfOrder.Scales
end
