import ScCosine

/-!
Section 4, lines 772–787. C. The translation formula is
proved under the 2π Fourier convention, for integrable physical
profiles. This module works before the integration in the
mollifier variable. All functions used in it are literal
functions, not representatives selected from L² classes.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph


def direct (f : Plane → ℂ) (ξ : Plane) :=
  ∫ x, conj (posPhase x ξ) * f x

def profile (n : Plane → ℝ) (x : Plane) : ℂ := ((n x - 1 : ℝ) : ℂ)

theorem phase_unit (x ξ : Plane) : ‖posPhase x ξ‖ = 1 := by
  rw [posPhase,Complex.norm_exp]
  simp

theorem direct_integrable {f : Plane → ℂ} (hf : Integrable f) (ξ : Plane) :
    Integrable (fun x => conj (posPhase x ξ) * f x) := by
  have hc : Continuous (fun x => conj (posPhase x ξ)) := by
    unfold posPhase
    fun_prop
  refine hf.norm.mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with x
  simp only [norm_mul,Complex.norm_conj,phase_unit,one_mul,le_refl]

theorem direct_translate (f : Plane → ℂ) (d ξ : Plane) :
    direct (fun x => f (x+d)) ξ = posPhase d ξ * direct f ξ := by
  let g : Plane → ℂ := fun x => conj (posPhase x ξ) * f x
  change (∫ x, conj (posPhase x ξ) * f (x+d)) = posPhase d ξ * ∫ x, g x
  rw [← integral_add_right_eq_self g d,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have he := phase_sub d (x+d) ξ
  rw [show d-(x+d) = -x by abel] at he
  have hn : posPhase (-x) ξ = conj (posPhase x ξ) := by
    have h := phase_sub 0 x ξ
    rw [zero_sub,show posPhase 0 ξ = 1 by simp [posPhase],one_mul] at h
    exact h.symm
  rw [hn] at he
  change conj (posPhase x ξ) * f (x+d) =
    posPhase d ξ * (conj (posPhase (x+d) ξ) * f (x+d))
  rw [← mul_assoc,he]

theorem phase_pair (d ξ : Plane) :
    (posPhase d ξ + posPhase (-d) ξ) / 2 =
      (Real.cos (2 * Real.pi * inner ℝ d ξ) : ℂ) := by
  unfold posPhase
  rw [inner_neg_left,Complex.ofReal_cos,Complex.cos]
  simp only [Complex.ofReal_mul,Complex.ofReal_neg]
  ring_nf

theorem translated_integrable {f : Plane → ℂ} (hf : Integrable f) (d : Plane) :
    Integrable (fun x => f (x+d)) := by
  exact
    (measurePreserving_add_right (volume : Measure Plane) d).integrable_comp_of_integrable hf

theorem central_integrable {n : Plane → ℝ} (hn : Integrable (profile n)) (d : Plane) :
    Integrable (profile (fun x => central n x d)) := by
  have he : profile (fun x => central n x d) =
      fun x => (profile n (x+d) + profile n (x + -d)) / 2 := by
    funext x
    simp only [profile,central,sub_eq_add_neg]
    push_cast
    ring
  rw [he]
  exact ((translated_integrable hn d).add (translated_integrable hn (-d))).div_const _

theorem direct_central {n : Plane → ℝ} (hn : Integrable (profile n)) (d ξ : Plane) :
    direct (profile (fun x => central n x d)) ξ =
      (Real.cos (2*Real.pi*inner ℝ d ξ) : ℂ) * direct (profile n) ξ := by
  have he : (fun x => conj (posPhase x ξ) * profile (fun z => central n z d) x) =
      fun x => (conj (posPhase x ξ) * profile n (x+d) +
        conj (posPhase x ξ) * profile n (x + -d)) / 2 := by
    funext x
    simp only [profile,central,sub_eq_add_neg]
    push_cast
    ring
  conv_lhs => unfold direct
  rw [he,integral_div,integral_add (direct_integrable (translated_integrable hn d) ξ)
    (direct_integrable (translated_integrable hn (-d)) ξ)]
  change (direct (fun x => profile n (x+d)) ξ +
    direct (fun x => profile n (x + -d)) ξ) / 2 = _
  rw [direct_translate,direct_translate,← phase_pair]
  ring


theorem direct_stencil {n : Plane → ℝ} (hn : Integrable (profile n))
    (r : ℝ) (y ξ : Plane) :
    direct (profile (fun x => stencil n x (r • y))) ξ =
      (stencilMultiplier (multiplierArgument r ξ y) : ℂ) * direct (profile n) ξ := by
  let d := r • y
  let e := (1/2:ℝ) • d
  let a := profile (fun x => central n x e)
  let b := profile (fun x => central n x d)
  have he : (fun x => conj (posPhase x ξ) * profile (fun z => stencil n z (r • y)) x) =
      fun x => (4 * (conj (posPhase x ξ) * a x) - conj (posPhase x ξ) * b x) / 3 := by
    funext x
    simp only [stencil,profile,a,b,e,d]
    push_cast
    ring
  have hc : 2 * Real.pi * inner ℝ e ξ = multiplierArgument r ξ y / 2 := by
    rw [show e = (1/2:ℝ) • d by rfl,real_inner_smul_left,multiplierArgument]
    unfold d
    ring
  conv_lhs => unfold direct
  rw [he,integral_div, integral_sub
    ((direct_integrable (central_integrable hn e) ξ).const_mul 4)
    (direct_integrable (central_integrable hn d) ξ),integral_const_mul]
  change (4 * direct a ξ - direct b ξ) / 3 = _
  unfold a b
  rw [direct_central hn,direct_central hn,hc,stencilMultiplier]
  unfold multiplierArgument d
  push_cast
  ring

#print axioms phase_unit
#print axioms direct_integrable
#print axioms direct_translate
#print axioms phase_pair
#print axioms translated_integrable
#print axioms central_integrable
#print axioms direct_central
#print axioms direct_stencil

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
