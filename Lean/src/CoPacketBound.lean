import CoPacketPhase

/-! Paper 4.3. The exponent M is real and chosen before the constants.
The estimate holds for all source frequencies. The model includes
both physical branches of the free resolvent. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal ComplexConjugate ContDiff
namespace Helmholtz.Paper.Window
open Helmholtz.Concentration Helmholtz.Paper.WKB
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

variable {R r B a b σ : ℝ}

variable {H F : ℝ → ℂ} {u : Plane × Plane → ℂ}

theorem packet_bound (hd : DivergenceRule)
    (hσ : |σ| = 1) (hs : R < r) (ha : 0 < a)
    (hf : HankelProfile σ H F) (hu : coneSymbol r B σ u)
    (b : ℝ) {M : ℝ} (hm : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ E ∈ Icc a b,
      ∀ x : Plane, ‖x‖ ≤ R → ∀ η : Plane,
      ‖freeAction h σ (radialH H E h) (conePacket u h η) x‖ ≤ C*h^M := by
  let m := ⌈M⌉₊
  obtain ⟨C,hc,h⟩ := packet_oscillation hd hσ hs ha hf hu b (m+2)
  refine ⟨C,hc,?_⟩
  rintro t ht E hE x hx η
  have ht₀ : 0 < t := ht.1
  by_cases hη : ‖η‖ ≤ B
  · let p : RayParam := (t,E,x,η)
    have hp : p ∈ rayParams R B a b := ⟨⟨ht.1.le,ht.2⟩,hE,by simpa using hx,by simpa using hη⟩
    have hmul := mul_le_mul (prefactor_bound hσ ht.1 ht.2) (h p hp ht₀)
      (norm_nonneg _) (by positivity)
    erw [← norm_mul,← direct_packet hs ha hf hu hp ht₀] at hmul
    refine hmul.trans ?_
    change (t^2)⁻¹*(C*t^(m+2)) ≤ _
    have hc₀ : (t^2)⁻¹*(C*t^(m+2)) = C*t^m := by
      rw [pow_add]
      field_simp
    rw [hc₀,← Real.rpow_natCast t m]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht₀ ht.2 (Nat.le_ceil M)) hc.le
  have hz : ∀ y : Plane, u (y,η) = 0 := by
    intro y
    by_contra hy
    exact hη (hu.2 (y,η) (subset_closure hy)).1
  simp only [freeAction,conePacket,hz,mul_zero,integral_zero,norm_zero]
  positivity

#print axioms packet_bound
end Helmholtz.Paper.Window
end
