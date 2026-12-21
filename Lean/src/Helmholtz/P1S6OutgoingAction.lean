import Helmholtz.P1S6OutgoingFree

/-! Lemma 6.2, lines 2310–2332. Class C. The outgoing condition follows directly from the free inverse, the volume equation and a polynomial resolvent bound. The returned wavefront test is uncut. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone

open Hankel
variable {t : ℕ → ℝ} {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ} {B : ℂ → ℂ}
  {G F : ℕ → LocalOp} {V : LocalOp} {u : ℕ → Waves area}

theorem outgoing_action {A : Op ℂ LocalOp}
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1) (hl : Tendsto t atTop (𝓝 0))
    (hk : Realizes volume (density χ) K) (hr : 2*π*χ.rOut ≤ 1/32) (hp : Rapid K)
    (hw : WeylTest coordinates K A) (hz : ZeroEstimate A)
    (hB : Outgoing B) (hu : Fundamental B)
    (hf : ∀ i, Represents area (F i) (radial coordinates (t i) B))
    (hg : ∀ i f, G i f = F i (f + V (G i f)))
    (hn : ∀ i, ‖G i‖ ≤ 93*(t i)⁻¹)
    (hv : ∀ f, sourceCut (V f) = V f)
    (hsrc : ∀ i, sourceCut (u i) = u i) (hm : Moderate t u)
    {a : Slice ℂ} (ha : ContDiff ℝ ∞ a) (hs : Active a) :
    Negligible t (fun i => realOp A (t i) a (G i (u i))) := by
  have h₁ : Moderate t (fun i => G i (u i)) :=
    hm.act ht (d:=1) (by norm_num : (0:ℝ) ≤ 93) (by simpa only [pow_one] using hn)
  have h₂ : Moderate t (fun i => V (G i (u i))) :=
    h₁.act (R:=fun _ => V) ht (d:=0) (norm_nonneg V) (fun _ => by simp)
  have h₃ := free_incoming ht ht' hk hr hw hB hu hf ha hs
  have h₄ := (negligible_apply ht h₃ hm).add (negligible_apply ht h₃ h₂)
  have h₅ : Negligible t (fun i => realOp (cutOp K A) (t i) a (G i (u i))) := by
    refine Eq.mp (congrArg (Negligible t) (funext ?_)) h₄
    intro i
    simp only [comp_apply,hsrc,hv,← map_add]
    rw [← hg]
  have h₆ := negligible_apply ht
    (cut_real_small hz hp ht hl (a:=fun _ => a) (fixed ha hs.compact)) h₁
  have h₇ := h₆.add h₅
  simpa only [sub_apply,sub_add_cancel] using h₇

#print axioms outgoing_action
end Cone
end Helmholtz.Instability.P1HS

