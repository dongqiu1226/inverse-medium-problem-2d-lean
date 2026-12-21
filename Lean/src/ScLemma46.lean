import ScDiagonalGram

/-!
Lemma 4.6, lines 1084–1099, relative to preceding lemmas.
Choose the phase radius uniformly on a compact reference
set. The transport input is used only on separated boxes.
The two-time error is an input from lines 957–960, and the
short operator bound is that of lines 969–970.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph


theorem masked_zero (h : ℝ) (κ : SpatialKernel) (A : Mask) (m : Plane → ℝ)
    (u : ResolvingRows) (x : Plane) (ha : A.1 x = 0)
    (hb : ∀ ξ : Plane, A.2 (x,ξ) = 0) (E : ℝ) :
    maskRow h κ A m u E x = 0 := by
  have hz (y : Plane) : left h κ A.2 x y = 0 := by simp [left,hb]
  simp [maskRow,applyMask,rightRow,ha,hz]

/-- The diagonal coefficient is fixed before h, the fields, and
their cutoffs. The reference geometry only sees a lower bound on
the momentum through the positivity of sampledEnergy. -/
theorem lemma_4_6_diagonal {m f : Fn} {Z : Set Phase} {C₀ ρ c τ : ℝ}
    (hf : CompleteFlow m) (hd : ContDiff ℝ 1 m)
    (hb : Bounds m C₀) (hflat : flatOutside m ρ) (hk : IsCompact Z)
    (hx : ∀ z ∈ Z, ‖z.1‖ ≤ ρ) (he : ∀ z ∈ Z, 0 < sampledEnergy m z)
    (hc : 0 < c) (hv : ∀ x : Plane, ‖x‖ ≤ ρ → Positive m f c x) (hτ : 0 < τ)
    (T : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ S : Set Plane, IsCompact S →
      ∀ K C D : ℝ, 0 ≤ K → 0 ≤ C → 0 ≤ D →
      ∀ a b h : ℝ, 0 < h → ∀ χ «ω» α : ℝ → ℝ,
      ∀ R : FieldPair, Continuous (bandProfile χ R) →
      (∀ x ∉ S, ∀ E, R.1 E x = 0) →
      Continuous «ω» → Continuous α →
      (∀ t ∈ Icc (-T) T, |t| < τ → α t = 1) →
      (∀ t ∈ Icc (-T) T, |longWeight «ω» α t| ≤ D) →
      ∀ x ∈ Z, ∀ A B : Set Phase,
      A ⊆ Metric.closedBall x d → B ⊆ Metric.closedBall x d →
      ∀ W V : Kernel, joint W → joint V → (∀ t, supportedPair S (W t)) →
      (∀ t ∈ Icc (-T) T, ¬ FlowNear m d t A B → ∀ x y, ‖W t x y‖ ≤ C*h) →
      (∀ t ∈ Icc (-T) T, ∀ x y, ‖V t x y‖ ≤ C*(h⁻¹)^2) →
      (∀ x y, ‖productKernel a b h χ R R x y -
        piece h T (wholeWeight «ω») W V x y‖ ≤ K) →
      ∀ P Q : Op, kernelAction P (productKernel a b h χ R R) →
      kernelAction Q (piece h T (shortWeight «ω» α) W V) → ‖Q‖ ≤ K →
      (∃ M : Signal →L[ℂ] BandData a b, measuresRows χ R M) ∧
      ∀ M : Signal →L[ℂ] BandData a b, measuresRows χ R M →
        ‖M‖ ≤ (4*Real.pi*h)*Real.sqrt (diagonalCost K C D T S) := by
  obtain ⟨d,hp,hmiss⟩ := diagonal_miss hf hd hb hflat hk hx he hc hv hτ T
  refine ⟨d,hp,?_⟩
  intro S hs K C D hK hC hD a b h hh χ «ω» α R hR hS hω ha hleft hweight
    x hX A B hA hB W V hW hV hcomp hprop hbasic herr P Q hp' hq hshort
  have hm (t : ℝ) (ht : τ ≤ |t|) (ht' : |t| ≤ T) :=
    hmiss x hX t ht ht' A B hA hB
  have hlong := diagonal_from_miss hh hC hD hω ha hleft hweight hW hV hm hprop hbasic
  have hnorm := diagonal_product hh hK hD hR hs hS hω ha hW hV hcomp
    hp' hq hshort herr hlong
  refine ⟨create_measurement a b hR hs (fun y hy E ↦ Or.inl (hS y hy E)),?_⟩
  intro M hM
  exact norm_factor hh (diagonal_cost_nonneg hK hD S C T) hM hp' hnorm


/-- Line 1089. The two individual bounds are precisely the
outputs of lemma_4_6_diagonal. Neither contains a cross term. -/
theorem lemma_4_6_cross {a b h K C₁ C₂ : ℝ} (hh : 0 < h) {χ : ℝ → ℝ}
    {R U : FieldPair} {P Q : Op} {M N : Signal →L[ℂ] BandData a b}
    (hM : measuresRows χ R M) (hN : measuresRows χ U N)
    (hp : kernelAction P (productKernel a b h χ R U))
    (hm : ‖M‖ ≤ (4*Real.pi*h)*Real.sqrt C₁)
    (hn : ‖N‖ ≤ (4*Real.pi*h)*Real.sqrt C₂) (hq : ‖Q‖ ≤ K) :
    ‖P‖ + ‖P-Q‖ ≤ 2*Real.sqrt C₁*Real.sqrt C₂ + K :=
  (cross_norm hh (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hM hN hp hm hn hq).2

#print axioms masked_zero
#print axioms lemma_4_6_diagonal
#print axioms lemma_4_6_cross

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
