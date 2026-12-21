import FinishDLongShort

/-! T¹ is the exact Gram operator minus the genuine short branch.
The two broad symbols appear only in the proof. The data of the
final kernel contain neither symbol nor a decay-order parameter. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set MeasureTheory Filter Causal LongChain
open scoped Topology Real ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap (Physics trim)
open Helmholtz.HourD (Operators)
open Helmholtz.HourD.Flight (ClassAt)
open Helmholtz.ShortSymbol (Symbol)

variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators} {U : ClassAt}
    {m n : ℝ → Plane → ℝ} {χ «ω» α : ℝ → ℝ} {l : Plane → ℝ}
    {a b S T A d k₀ : ℝ} {B L R : Symbol}

def exactLongOp (m n : ℝ → Plane → ℝ) (B : Symbol) (χ «ω» α : ℝ → ℝ)
    (l : Plane → ℝ) (h : ℝ) (Q : Op) :=
  Q - Early.restrictedOp m n B B χ (shortWeight «ω» α) l h

def exactLongK (D : Operators) (S a b : ℝ) (m n : ℝ → Plane → ℝ)
    (B : Symbol) (χ «ω» α : ℝ → ℝ) (l : Plane → ℝ) (h : ℝ)
    (w : Weights (m h)) (z : Weights (n h)) (x y : Plane) :=
  spectralKernel D S a b h χ l B w z x y -
    Early.restrictedKernel m n B χ (shortWeight «ω» α) l h x y

structure ExactBranch (D : Operators) (S a b : ℝ) (m n : ℝ → Plane → ℝ)
    (B : Symbol) (χ «ω» α : ℝ → ℝ) (l : Plane → ℝ) (h : ℝ)
    (w : Weights (m h)) (z : Weights (n h)) (Q : Op) : Prop where
  full : ProductAt D S a b h χ l B w z Q
  short : kernelAction (Early.restrictedOp m n B B χ (shortWeight «ω» α) l h)
    (Early.restrictedKernel m n B χ (shortWeight «ω» α) l h)
  action : kernelAction (exactLongOp m n B χ «ω» α l h Q)
    (exactLongK D S a b m n B χ «ω» α l h w z)
  continuous : Continuous (Function.uncurry (exactLongK D S a b m n B χ «ω» α l h w z))
  support : ∀ x y, 2 < ‖x‖ ∨ 2 < ‖y‖ → exactLongK D S a b m n B χ «ω» α l h w z x y = 0

set_option maxHeartbeats 2000000 in
theorem exact_path (P : Physics Y G D S k₀ A d) (H : TimeGap.Band χ «ω» a b T)
    (M : MediumAt G U m d) (O : MediumAt G U n d)
    (X : SpectralLeg D m χ «ω» l L S a b T) (Z : SpectralLeg D n χ «ω» l R S a b T)
    (hB : Causal.Fits S B) (hs : Inside 2 B) (hl : plateau l (21/16) (23/16))
    (hα : ContDiff ℝ 1 α) (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (w : Weights (m h)) (z : Weights (n h)),
      ∃ Q, ExactBranch D S a b m n B χ «ω» α l h w z Q ∧
        ∀ x y, ‖exactLongK D S a b m n B χ «ω» α l h w z x y -
          timePart m n B B L R χ «ω» α l T h x y‖ ≤ h^k := by
  have hz := Early.weights_short H hα
  have ht := Early.short_support H α
  have he := trim_pure hl.1 X.fits.1
  have hf := trim_pure hl.1 Z.fits.1
  filter_upwards [self_mem_nhdsWithin,exact_product_path P H M O X Z hB hs hl (k+1),
    Early.exact_short M.motion.smooth O.motion.smooth H.profile hB.1 hs hl hz ht,
    Early.short_pointwise M.motion.smooth O.motion.smooth H.profile hB.1 X.fits.1 Z.fits.1
      hB.2 hl X.broad Z.broad hz ht (k+1),
    mixed_joint M.motion.smooth hB.1 he H.profile,
    mixed_joint O.motion.smooth hB.1 hf H.profile,small_cost 2]
    with h hh hfull hshort herr hw hv hsmall w z
  have hp : 0 < h := hh
  obtain ⟨⟨Q,hQ⟩,hcost⟩ := hfull w z
  refine ⟨Q,⟨hQ,hshort.1,subtract_kernel hQ.acts hshort.1,
    hQ.continuous.sub hshort.2.1,?_⟩,?_⟩
  · intro x y hxy
    have ho : x ∉ diskTwo ∨ y ∉ diskTwo := by
      simpa [diskTwo,Metric.mem_closedBall] using hxy
    rw [exactLongK,hQ.support x y ho,hshort.2.2 x y ho,sub_self]
  intro x y
  have eq : timePart m n B B L R χ «ω» α l T h x y =
      partK m n B B (trim l L) (trim l R) χ (wholeWeight «ω») T h x y -
      partK m n B B (trim l L) (trim l R) χ (shortWeight «ω» α) T h x y := by
    unfold timePart partK
    rw [split_piece h T H.smooth.continuous hα.continuous hw hv,
      trim_piece hl.1 X.fits.1 Z.fits.1 hp]
  rw [eq,exactLongK,sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add (hcost x y) (herr x y)).trans ?_)
  rw [← two_mul]
  exact absorb_order hp hsmall k

end Helmholtz.Nontrapping.ShellGain.Late
end
