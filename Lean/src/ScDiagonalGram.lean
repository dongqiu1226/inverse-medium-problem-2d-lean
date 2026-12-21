import ScCompactSchur

/-!
Lemma 4.6, lines 1084–1099. The norm of χ M_B follows
from the diagonal case and the localized two-time identity.
For the cross term the two diagonal decompositions can have
different short-time cutoffs.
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


variable {a b h T D C K τ : ℝ} {χ «ω» α : ℝ → ℝ} {S : Set Plane}
variable {R U : FieldPair} {M N : Signal →L[ℂ] BandData a b}
variable {P Q : Op} {W V : Kernel}

def diagonalCost (K C D T : ℝ) (S : Set Plane) :=
  K + (1 + K + longCost C D T)*(area S+1)

theorem diagonal_cost_nonneg (hk : 0 ≤ K) (hd : 0 ≤ D) (S : Set Plane) (C T : ℝ) :
    0 ≤ diagonalCost K C D T S := by
  have h0 : 0 ≤ area S := ENNReal.toReal_nonneg
  have h1 := long_cost_nonneg hd C T
  unfold diagonalCost
  positivity

theorem diagonal_product (hh : 0 < h) (hk : 0 ≤ K) (hd : 0 ≤ D)
    (hR : Continuous (bandProfile χ R)) (hs : IsCompact S)
    (hS : ∀ x ∉ S, ∀ E, R.1 E x = 0)
    (hω : Continuous «ω») (ha : Continuous α) (hw : joint W) (hv : joint V)
    (hW : ∀ t, supportedPair S (W t))
    (hP : kernelAction P (productKernel a b h χ R R))
    (hQ : kernelAction Q (piece h T (shortWeight «ω» α) W V)) (hq : ‖Q‖ ≤ K)
    (herr : ∀ x y, ‖productKernel a b h χ R R x y -
        piece h T (wholeWeight «ω») W V x y‖ ≤ K)
    (hlong : ∀ x y, ‖piece h T (wholeWeight «ω») W V x y -
        piece h T (shortWeight «ω» α) W V x y‖ ≤ longCost C D T) :
    ‖P‖ ≤ diagonalCost K C D T S := by
  let F := productKernel a b h χ R R
  let G := piece h T (shortWeight «ω» α) W V
  let L := piece h T (wholeWeight «ω») W V
  have h₁ := (product_continuous hh hR hR a b).measurable
  have h₂ := piece_measurable h T (show Continuous (shortWeight «ω» α) from ha.mul (hω.pow 2))
    hw hv
  have hF := diagonal_support a b h χ hS
  have hG := piece_support h T (shortWeight «ω» α) V hW
  have hpair : supportedPair S (fun x y ↦ F x y-G x y) := by
    intro x y hy
    exact sub_eq_zero.mpr ((hF x y hy).trans (hG x y hy).symm)
  have h0 := long_cost_nonneg hd C T
  have hcap (x y : Plane) : ‖F x y - G x y‖ ≤ 1+K+longCost C D T := by
    calc
      _ ≤ ‖F x y-L x y‖ + ‖L x y-G x y‖ := by
        simpa [dist_eq_norm] using dist_triangle (F x y) (L x y) (G x y)
      _ ≤ _ := (add_le_add (herr x y) (hlong x y)).trans (by linarith)
  have hdiff := compact_schur hs (subtract_kernel hP hQ) (h₁.sub h₂) hpair
    (by positivity : 0 < 1+K+longCost C D T) hcap
  calc
    ‖P‖ = ‖Q + (P-Q)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hq hdiff)

theorem norm_factor (hh : 0 < h) (hk : 0 ≤ K)
    (hM : measuresRows χ R M) (hp : kernelAction P (productKernel a b h χ R R))
    (hP : ‖P‖ ≤ K) :
    ‖M‖ ≤ (4*Real.pi*h)*Real.sqrt K := by
  have he := product_gram hh hM hM hp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hk, sq ‖M‖, ← ContinuousLinearMap.norm_adjoint_comp_self M,
    ← he, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (scale_pos hh)]
  exact mul_le_mul_of_nonneg_left hP (scale_pos hh).le

theorem cross_norm (hh : 0 < h) {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hM : measuresRows χ R M) (hN : measuresRows χ U N)
    (hp : kernelAction P (productKernel a b h χ R U))
    (hm : ‖M‖ ≤ (4*Real.pi*h)*X) (hn : ‖N‖ ≤ (4*Real.pi*h)*Y)
    (hq : ‖Q‖ ≤ K) :
    ‖P‖ ≤ X*Y ∧ ‖P‖ + ‖P-Q‖ ≤ 2*X*Y + K := by
  have he := product_gram hh hM hN hp
  have h0 : ‖P‖ ≤ X*Y := by
    apply le_of_mul_le_mul_left _ (scale_pos hh)
    calc
      _ = ‖(adjoint M).comp N‖ := by
        rw [← he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos hh)]
      _ ≤ ‖adjoint M‖*‖N‖ := opNorm_comp_le _ _
      _ = ‖M‖*‖N‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ ((4*Real.pi*h)*X)*((4*Real.pi*h)*Y) :=
        mul_le_mul hm hn (norm_nonneg _) (by positivity)
      _ = _ := by unfold gramScale; ring
  exact ⟨h0,by linarith only [h0,hq,norm_sub_le P Q]⟩

#print axioms diagonal_cost_nonneg
#print axioms diagonal_product
#print axioms norm_factor
#print axioms cross_norm

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
