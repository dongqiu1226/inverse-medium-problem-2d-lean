import Helmholtz.P1S6Primitive

/-! Section 6. Elementary real L² identities for the transverse line. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def pair (f g : ℝ → ℝ) := ∫ y, f y * g y

variable {f g h : ℝ → ℝ}

theorem pair_symm (f g : ℝ → ℝ) : pair f g = pair g f := by
  unfold pair
  simp_rw [mul_comm (f _) (g _)]

theorem pair_nonneg (f : ℝ → ℝ) : 0 ≤ pair f f :=
  integral_nonneg (fun _ => mul_self_nonneg _)

theorem pair_scale (f g : ℝ → ℝ) (c : ℝ) :
    pair f (fun y => c*g y) = c*pair f g := by
  unfold pair
  simp_rw [mul_left_comm (f _) c (g _),integral_const_mul]

theorem pair_add (hf : Decays f) (hg : Decays g) (hh : Decays h) :
    pair f (fun y => g y + h y) = pair f g + pair f h := by
  unfold pair
  simp_rw [mul_add]
  exact integral_add (hf.mul hg).integrable (hf.mul hh).integrable

theorem pair_sub (hf : Decays f) (hg : Decays g) (hh : Decays h) :
    pair f (fun y => g y - h y) = pair f g - pair f h := by
  unfold pair
  simp_rw [mul_sub]
  exact integral_sub (hf.mul hg).integrable (hf.mul hh).integrable

theorem pair_square (hf : Decays f) (hg : Decays g) (c : ℝ) :
    pair (fun y => f y - c*g y) (fun y => f y - c*g y) =
      pair f f - 2*c * pair g f + c^2 * pair g g := by
  rw [pair_sub (hf.sub (hg.scale c)) hf (hg.scale c),pair_scale,
    pair_symm _ f,pair_symm _ g,pair_sub hf hf (hg.scale c),
    pair_sub hg hf (hg.scale c),pair_scale,pair_scale,pair_symm f g]
  ring

theorem pair_lower (q : ℝ) (hf : Regular f) (hg : Regular g) :
    pair f (lower q g) = pair (raise q f) g :=
  lower_adjoint q hf hg

theorem Regular.of_raise {q : ℝ} (hf : Decays f) (hr : Decays (raise q f)) :
    Regular f := by
  refine ⟨hf,?_⟩
  have he : deriv f = fun y => q*rho y*f y - raise q f y := by
    funext y
    rw [raise]
    ring
  rw [he]
  exact (hf.drift q).sub hr

theorem pair_factor {q : ℝ} (hf : Regular f) (hg : Regular g) (he : raise q g = f) :
    pair f f = pair (lower (q-1) g) (lower (q-1) g) + (q^2-(q-1)^2)*pair g g := by
  have hs : raise (q-1) (lower (q-1) g) = fun y => lower q f y - (q^2-(q-1)^2)*g y := by
    funext y
    rw [factor_left (q-1) hg.smooth, ← he, factor_right q hg.smooth]
    ring
  have hr : Regular (lower (q-1) g) := by
    apply Regular.of_raise (q:=q-1) (hg.lower_decay (q-1))
    rw [hs]
    exact (hf.lower_decay q).sub (hg.toDecays.scale _)
  rw [pair_lower (q-1) hr hg,hs,pair_symm _ g,
    pair_sub hg.toDecays (hf.lower_decay q) (hg.toDecays.scale _),
    pair_scale,pair_lower q hg hf,he]
  ring

#print axioms pair_symm
#print axioms pair_nonneg
#print axioms pair_scale
#print axioms pair_add
#print axioms pair_sub
#print axioms pair_square
#print axioms pair_lower
#print axioms Regular.of_raise
#print axioms pair_factor
end Helmholtz.Instability.P1Strip
