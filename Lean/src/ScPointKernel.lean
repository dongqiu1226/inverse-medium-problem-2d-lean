import ScDiracRows

/-!
Lemma 4.2, lines 893–896. Identification of the localized
operator kernel by Riesz duality. Fourier inversion is used
only after verifying L¹ of the transformed vector. The final
identity holds for every input in the actual complex L² space.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph


variable {J : Op} {h : ℝ} {m : ℕ} {q : Plane → Signal}

def sandwiched (J B : Op) : Op := J.comp (J.comp (B.comp (J.comp J)))

def weightedKernel (J B : Op) (q : Plane → Signal) (x y : Plane) :=
  inner ℂ (J (q x)) (B (J (q y)))

theorem bessel_symmetric (hj : Mult physical (fun ξ ↦ (bessel h m ξ : ℂ)) J) :
    SymmetricMap J :=
  symmetric_multiplier hj (by intro ξ; simp)

theorem bessel_integrable (hj : Mult physical (fun ξ ↦ (bessel h m ξ : ℂ)) J)
    (hq : ∀ x, (fun ξ ↦ physical (q x) ξ) =ᵐ[volume] sourceSymbol h m (fun _ ↦ 1) x)
    (f : Signal) : Integrable (fun ξ ↦ physical (J f) ξ) := by
  refine (L2.integrable_inner (𝕜 := ℂ) (physical (q 0)) (physical f)).congr ?_
  filter_upwards [hj f,hq 0] with ξ he hx
  change physical f ξ * conj (physical (q 0) ξ) = _
  rw [he,hx]
  simp [sourceSymbol,posPhase,mul_comm]

theorem bessel_ae (inv : InverseL1 physicalFrame)
    (hj : Mult physical (fun ξ ↦ (bessel h m ξ : ℂ)) J)
    (hq : ∀ x, (fun ξ ↦ physical (q x) ξ) =ᵐ[volume] sourceSymbol h m (fun _ ↦ 1) x)
    (f : Signal) : ∀ᵐ x ∂(volume : Measure Plane), J f x = inner ℂ (q x) f := by
  filter_upwards [inv (J f) (bessel_integrable hj hq f)] with x hx
  rw [point_evaluation hj hq]
  exact hx

theorem kernel_representation (inv : InverseL1 physicalFrame)
    (hj : Mult physical (fun ξ ↦ (bessel h m ξ : ℂ)) J)
    (hq : ∀ x, (fun ξ ↦ physical (q x) ξ) =ᵐ[volume] sourceSymbol h m (fun _ ↦ 1) x)
    (B : Op) (f : Signal) :
    ∀ᵐ x ∂(volume : Measure Plane),
      Integrable (fun y ↦ weightedKernel J B q x y * f y) ∧
      sandwiched J B f x = ∫ y, weightedKernel J B q x y * f y := by
  have hs := bessel_symmetric hj
  filter_upwards [bessel_ae inv hj hq (J (B (J (J f))))] with x hx
  let v := ContinuousLinearMap.adjoint B (J (q x))
  let w := J (J v)
  have he : (fun y ↦ inner ℂ (w y) (f y)) =ᵐ[volume]
      fun y ↦ weightedKernel J B q x y * f y := by
    filter_upwards [bessel_ae inv hj hq (J v)] with y hy
    change f y * conj (J (J v) y) = inner ℂ (J (q x)) (B (J (q y))) * f y
    rw [hy,← hs,inner_conj_symm]
    unfold v
    rw [ContinuousLinearMap.adjoint_inner_left,mul_comm]
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) w f).congr he,?_⟩
  change J (J (B (J (J f)))) x = _
  rw [hx,← hs,← ContinuousLinearMap.adjoint_inner_left,← hs,← hs,
    ← integral_congr_ae he,← L2.inner_def]


theorem row_kernel_bound (hj : ‖J‖ ≤ 1) (B : Op) (u v : Signal) :
    ‖inner ℂ (J u) (B (J v))‖ ≤ ‖B‖*‖u‖*‖v‖ := by
  have hu := energy_op_bound hj u
  have hv := energy_op_bound hj v
  rw [one_mul] at hu hv
  have ht := (B.le_opNorm (J v)).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_mul hu ht (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))

theorem kernel_pointwise (hh : 0 < h) (hj : ‖J‖ ≤ 1)
    (hq : ∀ x, ‖q x‖ ≤ sourceCost 1 * h⁻¹) (B : Op) (x y : Plane) :
    ‖weightedKernel J B q x y‖ ≤ (‖B‖ * sourceCost 1 ^ 2) * (h⁻¹)^2 := by
  refine (row_kernel_bound hj B (q x) (q y)).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (hq x) (norm_nonneg _))
    (hq y) (norm_nonneg _) (by unfold sourceCost; positivity)).trans_eq (by ring)

theorem regularized_kernel (inv : InverseL1 physicalFrame)
    (hh : 0 < h) (m : ℕ) :
    ∃ (J : Op) (q : Plane → Signal), ‖J‖ ≤ 1 ∧
      Mult physical (fun ξ ↦ (bessel h m ξ : ℂ)) J ∧
      (∀ x, ‖q x‖ ≤ sourceCost 1 * h⁻¹) ∧
      ∀ B : Op,
        (∀ x y, ‖weightedKernel J B q x y‖ ≤
          (‖B‖ * sourceCost 1 ^ 2) * (h⁻¹)^2) ∧
        ∀ f : Signal, ∀ᵐ x ∂(volume : Measure Plane),
          Integrable (fun y ↦ weightedKernel J B q x y * f y) ∧
          sandwiched J B f x = ∫ y, weightedKernel J B q x y * f y := by
  obtain ⟨J,hj,hJ⟩ := bessel_operator h m
  obtain ⟨q,hq⟩ := point_sources hh m
  refine ⟨J,q,hj,hJ,fun x ↦ (hq x).2,?_⟩
  intro B
  exact ⟨kernel_pointwise hh hj (fun x ↦ (hq x).2) B,
    kernel_representation inv hJ (fun x ↦ (hq x).1) B⟩

#print axioms bessel_symmetric
#print axioms bessel_integrable
#print axioms bessel_ae
#print axioms kernel_representation
#print axioms row_kernel_bound
#print axioms kernel_pointwise
#print axioms regularized_kernel

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
