import Mathlib.Analysis.Calculus.MeanValue
import Helmholtz.P1S6OperatorRate

/-! Lemma 6.3, lines 2513–2555. Class C. One-sided normalized finite differences, with no differentiability of quantized operators assumed. On any step segment, the value of the m-th quotient is within the same radius of c as the entire m-th derivative. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Difference

def step (t : ℝ) : ℕ → (ℝ → F) → ℝ → F
  | 0 => fun f b => f b
  | m+1 => fun f b => t⁻¹ • (step t m f (b+t) - step t m f b)

variable {t b : ℝ} {m : ℕ} {f g : ℝ → F}

theorem propagate (h : ∀ s : ℝ, 0 ≤ s → s ≤ m → HasDerivAt f (g (b+s*t)) (b+s*t)) :
    HasDerivAt (step t m f) (step t m g b) b := by
  induction m generalizing b with
  | zero => simpa [step] using h 0 le_rfl (by simp)
  | succ m ih =>
    have ha := ih (b:=b+t) (fun s h1 h2 => by
      rw [show b+t+s*t=b+(s+1)*t by ring]
      exact h (s+1) (by linarith) (by push_cast;linarith))
    have hb := ih (b:=b) (fun s h1 h2 => h s h1 (by push_cast;linarith))
    have hc : HasDerivAt (fun x => step t m f (x+t)) (step t m g (b+t)) b := by
      simpa [Function.comp_def] using ha.scomp b ((hasDerivAt_id' b).add_const t)
    exact (hc.sub hb).const_smul t⁻¹

theorem secant {C : ℝ} {c : F} (ht : t ≠ 0)
    (hd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (g (b+s*t)) (b+s*t))
    (he : ∀ s ∈ Icc (0:ℝ) 1, ‖g (b+s*t) - c‖ ≤ C) :
    ‖t⁻¹ • (f (b+t)-f b) - c‖ ≤ C := by
  let G (s : ℝ) := t⁻¹ • (f (b+s*t)-f b) - s • c
  have hh (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt G (g (b+s*t)-c) s := by
    have hi : HasDerivAt (fun u => b+u*t) t s := by
      simpa using ((hasDerivAt_id' s).mul_const t).const_add b
    have hu := (((hd s hs).scomp s hi).sub_const (f b)).const_smul t⁻¹
    simpa [G,Function.comp_def,inv_smul_smul₀ ht] using! hu.sub ((hasDerivAt_id' s).smul_const c)
  have hz := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hh s hs).hasDerivWithinAt) he (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  simpa [G] using hz


#print axioms step
#print axioms propagate
#print axioms secant
end Difference
end Helmholtz.Instability.P1Flow

