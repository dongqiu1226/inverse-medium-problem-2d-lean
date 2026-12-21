import ScPointKernel

/-!
Lemma 4.2, lines 893–896. An elementary two-sided regularization
argument in place of invoking an interpolation theorem. On the
frequency side j = (1+|2πhξ|²)^(-m-1) and T = 1/(j+η).
Thus J can be replaced by J² T at a cost η in operator norm.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph


def softened (J T : Op) : Op := J.comp (J.comp T)

theorem scalar_softening {a η : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) (he : 0 < η) :
    (a+η)⁻¹ ≤ η⁻¹ ∧ |a*(a*(a+η)⁻¹)| ≤ 1 ∧ |a-a*(a*(a+η)⁻¹)| ≤ η := by
  have hp : 0 < a+η := by positivity
  have hd : a-a*(a*(a+η)⁻¹) = a*η/(a+η) := by field_simp; ring
  have hx : 0 ≤ a*η/(a+η) := by positivity
  have hs : a*η/(a+η) ≤ η := by
    rw [div_le_iff₀ hp]
    nlinarith
  have h := one_div_le_one_div_of_le he (le_add_of_nonneg_left ha)
  rw [one_div,one_div] at h
  refine ⟨h,?_,?_⟩
  · rw [abs_of_nonneg (by positivity)]
    linarith
  · rw [hd,abs_of_nonneg hx]
    exact hs

theorem softening {J : Op} {h η : ℝ} {m : ℕ} (he : 0 < η)
    (hj : Mult physical (fun ξ ↦ (bessel h m ξ : ℂ)) J) :
    ∃ T : Op, ‖T‖ ≤ η⁻¹ ∧ ‖softened J T‖ ≤ 1 ∧ ‖J-softened J T‖ ≤ η := by
  let a := bessel h m
  let b := fun ξ ↦ ((a ξ + η)⁻¹ : ℝ)
  have hc : Continuous (fun ξ ↦ (b ξ : ℂ)) := by
    have hc' : Continuous a := bessel_continuous h m
    exact Complex.continuous_ofReal.comp ((hc'.add continuous_const).inv₀ (fun ξ ↦
      (add_pos (bessel_pos h m ξ) he).ne'))
  have scalar (ξ : Plane) := scalar_softening (bessel_pos h m ξ).le (bessel_one h m ξ) he
  obtain ⟨T,hT,ht⟩ := spectral_multiplier physical physicalFrame.surjective hc.measurable
    (inv_nonneg.mpr he.le) (fun ξ ↦ by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
        (inv_nonneg.mpr (add_pos (bessel_pos _ _ _) he).le)]
      exact (scalar ξ).1)
  let c := fun ξ ↦ a ξ * (a ξ * b ξ)
  have hs (v : Signal) : ∀ᵐ ξ ∂(volume : Measure Plane),
      physical (softened J T v) ξ = (c ξ : ℂ) * physical v ξ := by
    filter_upwards [hj (J (T v)),hj (T v),ht v] with ξ hx hy hz
    change physical (J (J (T v))) ξ = _
    rw [hx,hy,hz]
    unfold c
    push_cast
    unfold a
    ring
  refine ⟨T,hT,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    exact norm_from_symbol physicalFrame _ _ (m := fun ξ ↦ (c ξ : ℂ))
      zero_le_one (fun ξ ↦ by rw [Complex.norm_real,Real.norm_eq_abs]; exact (scalar ξ).2.1)
      (hs v)
  · apply ContinuousLinearMap.opNorm_le_bound _ he.le
    intro v
    refine norm_from_symbol physicalFrame _ _ (m := fun ξ ↦ ((a ξ - c ξ:ℝ) : ℂ))
      he.le (fun ξ ↦ by rw [Complex.norm_real,Real.norm_eq_abs]; exact (scalar ξ).2.2) ?_
    change ∀ᵐ ξ ∂(volume : Measure Plane),
      physical (J v - softened J T v) ξ = _ * physical v ξ
    rw [map_sub]
    filter_upwards [hj v,hs v,Lp.coeFn_sub (physical (J v)) (physical (softened J T v))]
      with ξ hu hv hw
    rw [hw,Pi.sub_apply,hu,hv,Complex.ofReal_sub,sub_mul]


theorem softening_identity {J : Op} (hs : SymmetricMap J) (T B : Op) (u v : Signal) :
    inner ℂ (softened J T u) (B (softened J T v)) =
      inner ℂ (T u) (sandwiched J B (T v)) := by
  change inner ℂ (J (J (T u))) (B (J (J (T v)))) = _
  rw [hs,hs]
  rfl

theorem matrix_cost {A B R : Op} (hA : ‖A‖ ≤ 1) (hR : ‖R‖ ≤ 1)
    {η : ℝ} (he : 0 < η) (hd : ‖A-R‖ ≤ η) (u v : Signal) :
    ‖inner ℂ (A u) (B (A v)) - inner ℂ (R u) (B (R v))‖ ≤
      2*‖B‖*η*‖u‖*‖v‖ := by
  have h₁ : ‖A u-R u‖ ≤ η*‖u‖ := energy_op_bound hd _
  have h₂ : ‖A v-R v‖ ≤ η*‖v‖ := energy_op_bound hd _
  have h₃ : ‖A v‖ ≤ ‖v‖ := by simpa using energy_op_bound hA v
  have h₄ : ‖R u‖ ≤ ‖u‖ := by simpa using energy_op_bound hR u
  have ha := (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _))
  have hb := (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
  have hsplit : inner ℂ (A u) (B (A v)) - inner ℂ (R u) (B (R v)) =
      inner ℂ (A u-R u) (B (A v)) + inner ℂ (R u) (B (A v-R v)) := by
    rw [map_sub,inner_sub_left,inner_sub_right]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_inner_le_norm _ _).trans
      (mul_le_mul h₁ ha (norm_nonneg _) (by positivity)))
    ((norm_inner_le_norm _ _).trans
      (mul_le_mul h₄ hb (norm_nonneg _) (norm_nonneg _)))).trans_eq ?_
  ring

theorem interpolation_cost {J : Op} {h η : ℝ} {m : ℕ} (he : 0 < η)
    (hj : Mult physical (fun ξ ↦ (bessel h m ξ : ℂ)) J) (hu : ‖J‖ ≤ 1)
    (B : Op) (u v : Signal) :
    ‖inner ℂ (J u) (B (J v))‖ ≤
      (2*‖B‖*η + ‖sandwiched J B‖*(η⁻¹)^2) * ‖u‖ * ‖v‖ := by
  obtain ⟨T,hT,hR,hd⟩ := softening he hj
  have hq := matrix_cost (B := B) hu hR he hd u v
  have heq := softening_identity (bessel_symmetric hj) T B u v
  have h₁ := energy_op_bound hT u
  have h₂ := energy_op_bound hT v
  have h₃ := ((sandwiched J B).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
  have h₄ := (norm_inner_le_norm (𝕜 := ℂ) (T u) (sandwiched J B (T v))).trans
    (mul_le_mul h₁ h₃ (norm_nonneg _) (by positivity))
  rw [← heq] at h₄
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hq h₄).trans_eq (by ring))

#print axioms scalar_softening
#print axioms softening
#print axioms softening_identity
#print axioms matrix_cost
#print axioms interpolation_cost

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
