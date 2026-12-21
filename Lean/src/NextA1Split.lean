import NextA1Mask

/-!
Stone's product formula for a mixed observation. The first input trace
alone forces support in the input variable. The first tested trace
forces support in the output variable. Their union is sufficient for
the compact Schur estimate.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early
open LongChain (Op)

open Set MeasureTheory Filter
open scoped Topology Real InnerProduct
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.ShellGain.Causal
open Helmholtz.Paper.SmoothRows (gram)

variable {a b h T A C D : ℝ} {χ ω α : ℝ → ℝ} {W V : Kernel}
    {R U : FieldPair} {F L P : Op} {K : Set Plane}

theorem mixed_support (a b h : ℝ) (χ : ℝ → ℝ)
    (hr : ∀ x ∉ K, ∀ E, R.1 E x = 0) (hu : ∀ y ∉ K, ∀ E, U.1 E y = 0) :
    supportedPair K (productKernel a b h χ R U) := by
  rintro x y (hx|hy)
  · simp [productKernel,densityPair,gram,hr x hx]
  simp [productKernel,densityPair,gram,hu y hy]

theorem split_action (hω : Continuous ω) (ha : Continuous α)
    (hw : joint W) (hv : joint V)
    (hf : kernelAction F (productKernel a b h χ R U))
    (hl : kernelAction L (piece h T (longWeight ω α) W V))
    (hp : kernelAction P (piece h T (shortWeight ω α) W V)) :
    kernelAction ((F-L)-P)
      (fun x y => productKernel a b h χ R U x y - piece h T (wholeWeight ω) W V x y) := by
  apply equal_kernel (subtract_kernel (subtract_kernel hf hl) hp)
  intro x y
  rw [← split_piece h T hω ha hw hv]
  abel

def splitCost (a b A C D T : ℝ) (K : Set Plane) :=
  (twoLoss a b A (timeCap T D C)+1)*(area K+1)

theorem split_positive (a b T : ℝ) (ha : 0 ≤ A) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (K : Set Plane) : 0 < splitCost a b A C D T K := by
  have ht := two_loss_nn a b ha (time_cap_nn T hd hc)
  have hv : 0 ≤ area K := ENNReal.toReal_nonneg
  unfold splitCost
  positivity

theorem split_bound (pair : BilinearPlancherel)
    (hh : 0 < h) (hu : h ≤ 1) (ha : 0 ≤ A) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hR : Continuous (bandProfile χ R)) (hU : Continuous (bandProfile χ U))
    (hw : joint W) (hv : joint V) (hω : Continuous ω) (hα : Continuous α)
    (hs : ∀ t ∉ Icc (-T) T, ω t = 0) (he : ∀ t, ω (-t) = ω t)
    (hcap : ∀ t ∈ Icc (-T) T, |ω t| ≤ D)
    (hW : ∀ t ∈ Icc (-T) T, ∀ x y, ‖W t x y‖ ≤ C*(h⁻¹)^2)
    (hV : ∀ t ∈ Icc (-T) T, ∀ x y, ‖V t x y‖ ≤ C*(h⁻¹)^2)
    (h₁ : windowLoss a b h 7 A χ ω R.1 U.1 W)
    (h₂ : windowLoss a b h 7 A χ ω R.2 U.2 V)
    (hK : IsCompact K) (hr : ∀ x ∉ K, ∀ E, R.1 E x = 0) (hi : ∀ y ∉ K, ∀ E, U.1 E y = 0)
    (hS : ∀ t, supportedPair K (W t))
    (hf : kernelAction F (productKernel a b h χ R U))
    (hl : kernelAction L (piece h T (longWeight ω α) W V))
    (hp : kernelAction P (piece h T (shortWeight ω α) W V)) :
    ‖(F-L)-P‖ ≤ splitCost a b A C D T K * h := by
  have ht := two_loss_nn a b ha (time_cap_nn T hd hc)
  have hact := split_action hω hα hw hv hf hl hp
  have hm := (product_continuous hh hR hU a b).measurable.sub
    (piece_measurable h T (show Continuous (wholeWeight ω) from hω.pow 2) hw hv)
  unfold splitCost
  rw [mul_right_comm]
  refine compact_schur hK hact hm ?_ (by positivity) ?_
  · intro x y hx
    dsimp only
    rw [mixed_support a b h χ hr hi x y hx,piece_support h T _ V hS x y hx,sub_self]
  intro x y
  refine (two_times pair hh hu (by norm_num) ha hc hd hR hU hw hv hω hs he hcap hW hV
    h₁ h₂ x y).trans ?_
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hh hu (by norm_num : (1:ℝ) ≤ 7))
    (by positivity) (by positivity)

end Helmholtz.Nontrapping.ShellGain.Early
end
