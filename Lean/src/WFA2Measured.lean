import CnCut
import AngularDensities

/-!
The two-angle observation as a scalar continuous pairing on L².
Only the incident probe and the positive-axis cut resolvent vary.
The first input to the complex inner product is conjugated.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology
open Helmholtz.Direct.Cut
open Helmholtz.Optimality.AngularParity (farConstant turn)
namespace Helmholtz.WFA2

def measured (P : Resolvent) (R : ℝ → Resolvent) (p : ℝ → ℝ → Space)
    (k θ α : ℝ) : ℂ :=
  farConstant k * inner ℂ (p k θ)
    (P (p k α + R k (((k : ℂ)^2) • P (p k α))))

theorem far_constant_continuous {k : ℝ} (hk : 0 < k) :
    ContinuousAt farConstant k := by
  have hn : (Real.sqrt (8 * π * k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  unfold farConstant
  exact (continuousAt_const.mul (Complex.continuous_ofReal.pow 2).continuousAt).div
    (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))).continuousAt hn

theorem measured_continuous (P : Resolvent) {R : ℝ → Resolvent} {p : ℝ → ℝ → Space}
    (hr : ∀ k : ℝ, 0 < k → ContinuousAt R k)
    (hp : Continuous (fun q : ℝ × ℝ ↦ p q.1 q.2)) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ measured P R p q.1 q.2.1 q.2.2)
      (Ioi 0 ×ˢ (univ : Set (ℝ × ℝ))) := by
  intro q hq
  have hk : 0 < q.1 := hq.1
  have hobs : Continuous (fun z : ℝ × ℝ × ℝ ↦ p z.1 z.2.1) :=
    hp.comp (continuous_fst.prodMk continuous_snd.fst)
  have hinc : Continuous (fun z : ℝ × ℝ × ℝ ↦ p z.1 z.2.2) :=
    hp.comp (continuous_fst.prodMk continuous_snd.snd)
  have hs : Continuous (fun z : ℝ × ℝ × ℝ ↦ ((z.1 : ℂ)^2) • P (p z.1 z.2.2)) :=
    ((Complex.continuous_ofReal.comp continuous_fst).pow 2).smul (P.continuous.comp hinc)
  have hR : ContinuousAt (fun z : ℝ × ℝ × ℝ ↦ R z.1) q :=
    (hr _ hk).comp continuousAt_fst
  have hf : ContinuousAt (fun z : ℝ × ℝ × ℝ ↦ farConstant z.1) q :=
    (far_constant_continuous hk).comp continuousAt_fst
  apply ContinuousAt.continuousWithinAt
  exact hf.mul (hobs.continuousAt.inner (𝕜 := ℂ)
    (P.continuous.continuousAt.comp
      (hinc.continuousAt.add (hR.clm_apply hs.continuousAt))))

#print axioms far_constant_continuous
#print axioms measured_continuous
end Helmholtz.WFA2
end
