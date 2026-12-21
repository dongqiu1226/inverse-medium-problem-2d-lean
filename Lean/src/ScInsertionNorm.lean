import ScAtomTail

/-!
Lemma 4.8, line 1241. Convert the integrable frequency
envelope into an L² row estimate for the difference between
the actual spatial row and the enlarged multiplier row.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


variable {h W C : ℝ} {β : Plane → ℝ} {a p : Plane → ℂ}
variable {u : Signal} {P : ℝ → Op}

theorem tail_norm (hh : 0 ≤ C) (hw : Integrable (fun ξ : Plane ↦ radialTail ‖ξ‖))
    (hb : (∫ ξ : Plane, radialTail ‖ξ‖) ≤ W)
    (hu : ∀ᵐ ξ : Plane, ‖physicalFrame u ξ‖ ≤ C*radialTail ‖ξ‖) :
    ‖u‖ ≤ C*Real.sqrt W := by
  have ht (ξ : Plane) : 0 ≤ radialTail ‖ξ‖ := by unfold radialTail; positivity
  have hp : 0 ≤ W := (integral_nonneg ht).trans hb
  apply le_of_sq_le_sq _ (by positivity)
  rw [signal_sq_mass,mul_pow,Real.sq_sqrt hp]
  refine (integral_mono_ae (Lp.memLp (physical u)).norm.integrable_sq
    (hw.const_mul (C^2)) ?_).trans ?_
  · filter_upwards [hu] with ξ hξ
    refine (pow_le_pow_left₀ (norm_nonneg _) hξ 2).trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have h1 : radialTail ‖ξ‖ ≤ 1 := by
      unfold radialTail
      exact div_le_self (by norm_num) (one_le_pow₀ (by simp))
    rw [sq]
    exact mul_le_of_le_one_right (ht _) h1
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

theorem multiplier_leak (hh : 0 < h) (hc : 0 ≤ C)
    (hw : Integrable (fun ξ : Plane ↦ radialTail ‖ξ‖))
    (hb : (∫ ξ : Plane, radialTail ‖ξ‖) ≤ W)
    (hβ : ∀ ξ, 0 ≤ β ξ ∧ β ξ ≤ 1) (hP : Acts physicalFrame P (complexSymbol β))
    (hs : ∀ᵐ ξ : Plane, β (scaled h ξ) ≠ 1 →
      ‖physicalFrame u ξ‖ ≤ C*radialTail ‖ξ‖) :
    ‖u-P h u‖ ≤ C*Real.sqrt W := by
  apply tail_norm hc hw hb
  rw [map_sub]
  filter_upwards [hs,hP h hh u,Lp.coeFn_sub (physicalFrame u) (physicalFrame (P h u))]
    with ξ hx he hy
  rw [hy,Pi.sub_apply,he]
  by_cases ht : β (scaled h ξ) = 1
  · simp only [complexSymbol,ht,Complex.ofReal_one,one_mul,sub_self,norm_zero]
    unfold radialTail
    positivity
  have hq : ‖1-complexSymbol β (scaled h ξ)‖ ≤ 1 := by
    rw [complexSymbol,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hβ _).2)]
    exact sub_le_self _ (hβ _).1
  rw [show physicalFrame u ξ - complexSymbol β (scaled h ξ)*physicalFrame u ξ =
    (1-complexSymbol β (scaled h ξ))*physicalFrame u ξ by ring,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hq).trans (hx ht)


theorem row_of_difference {d : Signal} {F : Plane → ℂ}
    (hm : AEStronglyMeasurable F volume)
    (he : ∀ᵐ x : Plane, ‖F x‖ = ‖d x‖) (hb : ‖d‖ ≤ C) :
    rowSize F C := by
  have he' : (fun x ↦ ‖F x‖^2) =ᵐ[volume] fun x ↦ ‖d x‖^2 := by
    filter_upwards [he] with x h
    rw [h]
  refine ⟨⟨hm,(Lp.memLp d).norm.integrable_sq.congr he'.symm⟩,?_⟩
  rw [integral_congr_ae he',← signal_energy]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

theorem inserted_size (inv : InverseL1 physicalFrame)
    (hh : 0 < h) (hc : Continuous β) (hk : HasCompactSupport β)
    (hP : Acts physicalFrame P (complexSymbol β))
    (ha : Continuous a) (hp : Integrable p)
    (hu : ∀ᵐ x : Plane, u x = conjugateAtom a p x)
    (hb : ‖u-P h u‖ ≤ C) :
    rowSize (fun y ↦ a y*incomingRow p y - incomingRow (inserted h β u) y) C := by
  obtain ⟨hi,he,_⟩ := inserted_values inv hh hc hk hP u
  refine row_of_difference
    ((ha.mul (incoming_cont hp)).sub (incoming_cont hi)).aestronglyMeasurable ?_ hb
  filter_upwards [he,hu,Lp.coeFn_sub u (P h u)] with y hy hx hs
  rw [hs,Pi.sub_apply,hx,hy,conjugateAtom]
  conv_rhs => rw [← Complex.norm_conj,map_sub,starRingEnd_self_apply]

#print axioms tail_norm
#print axioms multiplier_leak
#print axioms row_of_difference
#print axioms inserted_size

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
