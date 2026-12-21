import ScOffWindow

/-!
Lemma 4.3, lines 910–914 and 944. Jointly continuous rows for
the same propagator and the same spectral cutoff. The off-band
bound is deduced from row factorization. There is no hypothesis
on an off-band oscillatory integral.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {p : Ω → ℝ} {Λ h F D K T : ℝ}
variable {P Q A C H : Op} {U : ℝ → Op} {χ «ω» : ℝ → ℝ} {m : ℕ}

def rowCost (D K : ℝ) := D * K * sourceCost 1

theorem dual_row_bound {A J : Op} {x : Signal} (ha : ‖A‖ ≤ D*K)
    (hj : ‖J‖ ≤ 1) (hx : ‖x‖ ≤ sourceCost 1*h⁻¹) :
    ‖ContinuousLinearMap.adjoint A (J x)‖ ≤ rowCost D K*h⁻¹ := by
  have he : ‖ContinuousLinearMap.adjoint A‖ ≤ D*K := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact ha
  have hu : ‖J x‖ ≤ sourceCost 1*h⁻¹ :=
    (energy_op_bound hj x).trans (by simpa using hx)
  refine (energy_op_bound he (J x)).trans
    ((mul_le_mul_of_nonneg_left hu ((norm_nonneg _).trans ha)).trans_eq ?_)
  unfold rowCost
  ring

theorem spectral_rows (inv : InverseL1 physicalFrame) (hs : 0 < h)
    (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (clip : Mult Φ (clipped p Λ) Q) (hΛ : 0 ≤ Λ)
    (hh : Mult Φ (fun ξ ↦ (χ (p ξ):ℂ)) H)
    (hb : ∀ r, Λ < |r| → χ r = 0) (hf : ‖H‖ ≤ F)
    (hp : Mult Φ (energyMask p Λ) P) (hn : ‖P‖ ≤ 1)
    (hk : 0 ≤ K) (hd : 0 ≤ D) (he : EnergyRegular Φ p Λ h m K)
    (ha : SobolevBound A m h D) (hc : SobolevBound C m h D) :
    ∃ (W : Kernel) (g e : Plane → Signal),
      joint W ∧ KernelOf W (propagated A C U H) ∧
      (∀ t x y, W t x y = inner ℂ (g x) (U t (H (e y)))) ∧
      (∀ x, ‖g x‖ ≤ rowCost D K*h⁻¹) ∧ (∀ y, ‖e y‖ ≤ rowCost D K*h⁻¹) := by
  obtain ⟨J,hJ,hj⟩ := bessel_operator h m
  obtain ⟨q,hq⟩ := point_sources hs m
  have hq' := point_continuous hj (fun x ↦ (hq x).1)
  obtain ⟨L,hL,hl⟩ := factor_band hj hp hn hk hd he ha
  obtain ⟨R,hR,hr⟩ := factor_band hj hp hn hk hd he hc
  have hps := symmetric_multiplier hp (by intro ξ; unfold energyMask; split_ifs <;> simp)
  let S := fun t ↦ (U t).comp H
  let R' := ContinuousLinearMap.adjoint R
  let B := fun t ↦ L.comp ((S t).comp R')
  let W : Kernel := fun t ↦ weightedKernel J (B t) q
  have hS (t : ℝ) : ‖S t‖ ≤ F := (comp_contraction (spectral_norm_one ev t) _).trans hf
  have hx (ξ : Ω) (hg : Λ < |p ξ|) : (χ (p ξ):ℂ) = 0 := by rw [hb _ hg]; simp
  let g := fun x ↦ ContinuousLinearMap.adjoint L (J (q x))
  let e := fun x ↦ R' (J (q x))
  refine ⟨W,g,e,kernel_continuity hS (window_strong ev clip hΛ hh hx) L R' J hq',
    ?_,?_,fun x ↦ dual_row_bound hL hJ (hq x).2,fun y ↦ dual_row_bound hR hJ (hq y).2⟩
  · intro t f
    have heq : sandwiched J (B t) = propagated A C U H t := by
      ext u : 1
      have hm := window_multiplier ev hh t
      have hz (ξ : Ω) (hu : Λ < |p ξ|) : phase p (1*t) h ξ * (χ (p ξ):ℂ) = 0 :=
        by rw [hx ξ hu,mul_zero]
      change J (J (L (S t (ContinuousLinearMap.adjoint R (J (J u)))))) =
        A (S t (ContinuousLinearMap.adjoint C u))
      rw [hl,adjoint_factor (bessel_symmetric hj) hps hr]
      exact congrArg A (projected_multiplier hp hm hz _)
    rw [← heq]
    exact kernel_representation inv hj (fun x ↦ (hq x).1) (B t) f
  · intro t x y
    unfold g
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl


theorem off_density (inv : InverseL1 physicalFrame) (hh : 0 < h) (hu : h ≤ 1)
    (onto : Function.Surjective Φ) (hmeas : Measurable p)
    (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (clip : Mult Φ (clipped p Λ) Q) (hΛ : 0 ≤ Λ)
    (hχ : Mult Φ (fun ξ ↦ (χ (p ξ):ℂ)) H)
    (hb : ∀ r, Λ < |r| → χ r = 0) (hf : ‖H‖ ≤ F)
    (hp : Mult Φ (energyMask p Λ) P) (hn : ‖P‖ ≤ 1)
    (hk : 0 ≤ K) (hd : 0 ≤ D) (he : EnergyRegular Φ p Λ h m K)
    (ha : SobolevBound A m h D) (hc : SobolevBound C m h D)
    (hw : ContDiff ℝ ∞ «ω») (ht : 0 ≤ T)
    (hm : VanishesAt «ω» (-T)) (hw' : VanishesAt «ω» T)
    (hs : ∀ t, t ∉ Ioc (-T) T → «ω» t = 0) :
    ∃ W : Kernel, joint W ∧ KernelOf W (propagated A C U H) ∧
      ∀ M δ : ℝ, 0 < M → 0 < δ → ∀ n : ℕ, M+3 ≤ (n:ℝ) →
      ∀ E : ℝ, (∀ r, χ r ≠ 0 → δ ≤ |r-E|) →
      ∀ x y, ‖timeKernel h «ω» W E x y‖ ≤
        offCost n (gapFactor δ Λ) T «ω» (rowCost D K) (F*rowCost D K) *
          h^M * (1+|E|)^(-M) := by
  obtain ⟨W,g,e,hW,hrep,hrow,hg,hy⟩ :=
    spectral_rows inv hh ev clip hΛ hχ hb hf hp hn hk hd he ha hc
  refine ⟨W,hW,hrep,?_⟩
  intro M δ _ hδ n hN E hgap x y
  have hκ := gap_factor_positive hδ hΛ
  obtain ⟨R,hR,hr⟩ := gap_multiplier onto hmeas hκ E
  have haway := away_input hχ hb hδ hΛ hgap (e y)
  have hF := (norm_nonneg _).trans hf
  have hcost : 0 ≤ rowCost D K := by unfold rowCost sourceCost; positivity
  have hv : ‖H (e y)‖ ≤ F*rowCost D K*h⁻¹ :=
    (energy_op_bound hf _).trans ((mul_le_mul_of_nonneg_left (hy y) hF).trans_eq
      (mul_assoc _ _ _).symm)
  exact off_window_bound ev clip hΛ hr hκ hR haway hw hh hu ht hm hw' hs
    (fun t ↦ hrow t x y) hcost (mul_nonneg hF hcost) (hg x) hv hN

#print axioms dual_row_bound
#print axioms spectral_rows
#print axioms off_density

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
