import Helmholtz.P1S4Short
import Helmholtz.P1S4ModeBound
import Helmholtz.P1S4BoundAmp

/-! Lemma 4.4, C. One uniform first-jet estimate for every
momentum slice of the actual real cutoff in the principal symbol. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Rows Helmholtz.P1S4Amplitudes
open scoped Real ContDiff
namespace Helmholtz.P1S4Actual

def lift (b : Symbol) (z : Pair) := (b z.1 z.2 : ℂ)

variable {b : Symbol} {A R : ℝ}

theorem budget (hb : ContDiff ℝ ∞ (Function.uncurry b))
    (hk : HasCompactSupport (Function.uncurry b)) :
    ∃ A R : ℝ, Budget (lift b) A R := by
  have hd : ContDiff ℝ ∞ (lift b) := Complex.ofRealCLM.contDiff.comp hb
  have hl : HasCompactSupport (lift b) := by
    change HasCompactSupport (Complex.ofRealCLM ∘ Function.uncurry b)
    exact hk.comp_left rfl
  obtain ⟨A,hA,ha⟩ := P1S4Short.bounded_cutoff hl hd.continuous
  obtain ⟨B,hB,hb⟩ := P1S4Short.bounded_cutoff (hl.fderiv ℝ) (hd.continuous_fderiv (by simp))
  obtain ⟨D,hD,hd'⟩ := hl.isCompact.isBounded.exists_pos_norm_le
  refine ⟨A+B,D/(2*π),hd,by positivity,by positivity,fun z => (ha z).trans
    (le_add_of_nonneg_right hB.le),fun z => (hb z).trans (le_add_of_nonneg_left hA.le),?_⟩
  intro z hz
  rw [mul_div_cancel₀ _ (by positivity)]
  exact (_root_.norm_snd_le z).trans (hd' z (subset_tsupport _ hz))

theorem slice (hb : Budget (lift b) A R) (p : Plane) :
    Bound (fun ξ => (b p ξ:ℂ)) (2*π*R) A := by
  let i := fun ξ : Plane => (p,ξ)
  have hi : ContDiff ℝ ∞ i := contDiff_const.prodMk contDiff_id
  refine ⟨hb.pos.le,hb.smooth.comp hi,fun x _ => hb.symbol (p,x),?_⟩
  intro x _
  let L := (0 : Plane →L[ℝ] Plane).prod (ContinuousLinearMap.id ℝ Plane)
  have he : HasFDerivAt i L x := (hasFDerivAt_const p x).prodMk (hasFDerivAt_id x)
  have hh := (hb.smooth.differentiable (by simp) (i x)).hasFDerivAt.comp x he
  change ‖fderiv ℝ (lift b ∘ i) x‖ ≤ A
  rw [hh.fderiv]
  refine (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans
    (hb.derivative _))
  apply opNorm_le_bound _ zero_le_one
  intro y
  simp [L,Prod.norm_def]

theorem support_slice (hb : Budget (lift b) A R) (p : Plane) :
    tsupport (fun ξ => (b p ξ:ℂ)) ⊆ closedBall 0 (2*π*R) := by
  apply closure_minimal _ isClosed_closedBall
  intro ξ hξ
  rw [mem_closedBall,dist_zero_right]
  exact hb.support (p,ξ) hξ

#print axioms budget
#print axioms slice
#print axioms support_slice
end Helmholtz.P1S4Actual
end
