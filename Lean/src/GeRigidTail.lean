import GeRigidTriangle

/-!
Lemma 5.3, lines 1568–1573. Classification C.
Length of a terminal subarc, computed directly from the derivative
on the closed interval. The original speed is optical, not Euclidean.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

variable {b d : ℝ} {n : Index} {x y : Plane} {γ : Arc}

def terminal (d : ℝ) (t : ℝ) := d+(1-d)*t

theorem terminal_into (hd : d ∈ seg) : MapsTo (terminal d) seg seg := by
  intro u hu
  unfold terminal
  have hh := sub_nonneg.mpr hd.2
  exact ⟨add_nonneg hd.1 (mul_nonneg hh hu.1),
    by nlinarith [mul_nonneg hh (sub_nonneg.mpr hu.2)]⟩

theorem terminal_path (h : Admissible b x y γ) (hd : d ∈ seg) :
    Admissible b (γ d) y (γ ∘ terminal d) := by
  refine ⟨h.1.comp ?_ (terminal_into hd),?_,?_,h.2.2.2.comp (terminal_into hd)⟩
  · apply ContDiff.contDiffOn
    unfold terminal
    fun_prop
  · simp [terminal]
  · rw [Function.comp_apply,terminal,mul_one,show d+(1-d) = 1 by ring,h.2.2.1]

theorem terminal_length (h : Admissible b x y γ) (hs : constantSpeed n γ)
    (hd : d ∈ seg) :
    length n (γ ∘ terminal d) = (1-d)*length n γ := by
  calc
    _ = ∫ _t in (0:ℝ)..1, (1-d)*length n γ := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro t ht
      have hu := terminal_into hd ht
      have hf : HasDerivAt (terminal d) (1-d) t := by
        exact (((hasDerivAt_id' t).const_mul (1-d)).const_add d).congr_deriv (mul_one _)
      have hh := (h.1.differentiableOn one_ne_zero _ hu).hasDerivWithinAt.scomp t
        hf.hasDerivWithinAt (terminal_into hd)
      dsimp only
      rw [← hs _ hu,spd,hh.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht),
        norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hd.2),Function.comp_apply,spd]
      ring
    _ = _ := by simp

theorem short_initial (h : Admissible b x y γ) (hs : constantSpeed n γ)
    (hd : d ∈ seg) (hf : ∀ t ∈ Icc (0:ℝ) d, n (γ t) = 1) :
    ‖γ d-x‖ ≤ d*length n γ := by
  rw [← derivative_integral h hd]
  refine (intervalIntegral.norm_integral_le_integral_norm hd.1).trans ?_
  have he : (∫ t in (0:ℝ)..d, ‖derivWithin γ seg t‖) =
      ∫ _t in (0:ℝ)..d, length n γ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hd.1]
    intro t ht
    simpa only [hf t ht,Real.sqrt_one,one_mul,spd] using
      hs t (show t ∈ seg from ⟨ht.1,ht.2.trans hd.2⟩)
  rw [he]
  simp

#print axioms terminal_into
#print axioms terminal_path
#print axioms terminal_length
#print axioms short_initial
end Helmholtz.Simple.Rigidity
end
