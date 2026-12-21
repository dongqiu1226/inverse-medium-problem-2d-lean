import ScKernelContinuity

/-!
Lemma 4.2, first assertion, manuscript lines 799–800.
Construction of a single continuous kernel for all real times
for the localized propagator. Two-sided cutoffs may differ.
The same kernel carries any improvement from the separated
L² estimate.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph


def KernelOf (W : (ℝ → Plane → Plane → ℂ)) (S : ℝ → Op) : Prop :=
  ∀ t (f : Signal), ∀ᵐ x ∂(volume : Measure Plane),
    Integrable (fun y ↦ W t x y * f y) ∧ S t f x = ∫ y, W t x y * f y

def joint (W : (ℝ → Plane → Plane → ℂ)) := Continuous (fun p : ℝ × Plane × Plane ↦ W p.1 p.2.1 p.2.2)

def propagated (A C : Op) (U : ℝ → Op) (H : Op) (t : ℝ) :=
  tested A ((U t).comp H) C

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {E : Ω → ℝ} {Λ h F D K : ℝ}
variable {P Q A C H : Op} {U : ℝ → Op} {b : Ω → ℂ} {m : ℕ}

theorem window_band (hh : Mult Φ b H)
    (hb : ∀ ξ, Λ < |E ξ| → b ξ = 0) (x : Signal) :
    InBand Φ E Λ (H x) := by
  unfold InBand
  filter_upwards [hh x] with ξ hx
  intro he
  rw [hx,hb ξ he,zero_mul]

theorem window_strong
    (ev : ∀ t, Mult Φ (phase E (1*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    (hh : Mult Φ b H) (hb : ∀ ξ, Λ < |E ξ| → b ξ = 0) (u : Signal) :
    Continuous (fun t ↦ ((U t).comp H) u) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (band_evolves ev clip hΛ (window_band hh hb u) t).2.2.continuousAt

theorem window_multiplier
    (ev : ∀ t, Mult Φ (phase E (1*t) h) (U t)) (hh : Mult Φ b H) (t : ℝ) :
    Mult Φ (fun ξ ↦ phase E (1*t) h ξ * b ξ) ((U t).comp H) := by
  intro x
  filter_upwards [ev t (H x),hh x] with ξ hx hy
  rw [ContinuousLinearMap.comp_apply,hx,hy,mul_assoc]

theorem window_kernel (inv : InverseL1 physicalFrame) (hs : 0 < h)
    (ev : ∀ t, Mult Φ (phase E (1*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    (hh : Mult Φ b H) (hb : ∀ ξ, Λ < |E ξ| → b ξ = 0) (hf : ‖H‖ ≤ F)
    (hp : Mult Φ (energyMask E Λ) P) (hn : ‖P‖ ≤ 1)
    (hk : 0 ≤ K) (hd : 0 ≤ D) (he : EnergyRegular Φ E Λ h m K)
    (ha : SobolevBound A m h D) (hc : SobolevBound C m h D) :
    ∃ W : (ℝ → Plane → Plane → ℂ), joint W ∧ KernelOf W (propagated A C U H) ∧
      (∀ t x y, ‖W t x y‖ ≤ ((D*K)^2 * F * sourceCost 1^2) * (h⁻¹)^2) ∧
      ∀ t M Z : ℝ, 0 ≤ Z → ‖propagated A C U H t‖ ≤ Z*h^(3*(M+2)) →
        ∀ x y, ‖W t x y‖ ≤ (2*((D*K)^2*F)+Z)*(sourceCost 1)^2*h^M := by
  obtain ⟨J,hJ,hj⟩ := bessel_operator h m
  obtain ⟨q,hq⟩ := point_sources hs m
  have hq' := point_continuous hj (fun x ↦ (hq x).1)
  obtain ⟨L,hL,hl⟩ := factor_band hj hp hn hk hd he ha
  obtain ⟨R,hR,hr⟩ := factor_band hj hp hn hk hd he hc
  have hps := symmetric_multiplier hp (by
    intro ξ
    unfold energyMask
    split_ifs <;> simp)
  let S := fun t ↦ (U t).comp H
  let R' := ContinuousLinearMap.adjoint R
  let B := fun t ↦ L.comp ((S t).comp R')
  let W : (ℝ → Plane → Plane → ℂ) := fun t ↦ weightedKernel J (B t) q
  have hr' : ‖R'‖ ≤ D*K := by
    unfold R'
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hR
  have hS (t : ℝ) : ‖S t‖ ≤ F := (comp_contraction (spectral_norm_one ev t) _).trans hf
  have hB (t : ℝ) : ‖B t‖ ≤ (D*K)^2*F :=
    (comp_bound hL (comp_bound (hS t) hr')).trans_eq (by ring)
  have heq (t : ℝ) : sandwiched J (B t) = propagated A C U H t := by
    ext u : 1
    have hm := window_multiplier ev hh t
    have hx (ξ : Ω) (hz : Λ < |E ξ|) : phase E (1*t) h ξ * b ξ = 0 := by
      rw [hb ξ hz,mul_zero]
    change J (J (L (S t (ContinuousLinearMap.adjoint R (J (J u)))))) =
      A (S t (ContinuousLinearMap.adjoint C u))
    rw [hl,adjoint_factor (bessel_symmetric hj) hps hr]
    exact congrArg A (projected_multiplier hp hm hx _)
  refine ⟨W,kernel_continuity hS (window_strong ev clip hΛ hh hb) L R' J hq',?_,?_,?_⟩
  · intro t f
    rw [← heq]
    exact kernel_representation inv hj (fun x ↦ (hq x).1) (B t) f
  · intro t x y
    exact (kernel_pointwise hs hJ (fun x ↦ (hq x).2) (B t) x y).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hB t) (sq_nonneg _)) (sq_nonneg _))
  · intro t M Z hZ hu
    rw [← heq] at hu
    exact lifted_kernel hs hj hJ (hB t) hZ hu (fun x ↦ (hq x).2)

#print axioms window_band
#print axioms window_strong
#print axioms window_multiplier
#print axioms window_kernel

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
