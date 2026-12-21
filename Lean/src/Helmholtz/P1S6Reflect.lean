import Helmholtz.P1S6PhaseTransfer

/-! Section 6. Reflection of the horizontal direction, including the equation and Fourier tails. -/
noncomputable section
open scoped ContDiff Real FourierTransform
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def flipX (w : ℝ × ℝ → ℂ) (z : ℝ × ℝ) := w (-z.1,z.2)
def reflect (f : ℝ → ℂ) (x : ℝ) := f (-x)

variable {w : ℝ × ℝ → ℂ} {ψ χ : ℝ → ℂ}

theorem Patch.flipX_patch (hw : Patch w) : Patch (flipX w) :=
  hw.mirror.flip_patch.mirror

theorem Patch.flipX_dy (hw : Patch w) : dy (flipX w) = flipX (dy w) := by
  funext z
  exact (congrFun (hw.flipX_patch.derivY z.1) z.2).symm.trans
    (congrFun (hw.derivY (-z.1)) z.2)

theorem Patch.flipX_dx (hw : Patch w) : dx (flipX w) = fun z => -flipX (dx w) z := by
  funext z
  have h := (hw.lineX z.2).reflected_deriv
  rw [hw.derivX] at h
  exact (congrFun (hw.flipX_patch.derivX z.2) z.1).symm.trans (congrFun h z.1)

theorem Patch.flipX_dxx (hw : Patch w) : dx (dx (flipX w)) = flipX (dx (dx w)) := by
  funext z
  refine (congrFun (hw.flipX_patch.px.derivX z.2) z.1).symm.trans ?_
  rw [hw.flipX_dx,deriv.fun_neg,hw.px.flipX_patch.derivX,hw.px.flipX_dx]
  simp

theorem Patch.flipX_helm (hw : Patch w) (q : ℝ) :
    helm q (flipX w) = flipX (helm q w) := by
  rw [hw.flipX_patch.helm_eq,hw.flipX_dxx,hw.flipX_dy,hw.py.flipX_dy,hw.helm_eq]
  rfl

theorem reflect_support (ψ : ℝ → ℂ) {x : ℝ} (hx : x ∈ tsupport (reflect ψ)) :
    -x ∈ tsupport ψ :=
  (closure_minimal (s:=Function.support (reflect ψ)) (t:=Neg.neg ⁻¹' tsupport ψ)
    (fun _ h => subset_tsupport _ h) ((isClosed_tsupport _).preimage continuous_neg)) hx

def BackStrip (ψ χ : ℝ → ℂ) (w : ℝ × ℝ → ℂ) (C : ℝ) :=
  ∀ x ∈ tsupport ψ, ∀ t ∈ Icc (0:ℝ) π, ∀ y ∈ tsupport χ, ‖w (x-t,y)‖ ≤ C

theorem BackStrip.reflect_eq {C : ℝ} (hw : BackStrip ψ χ w C) :
    OnStrip (reflect ψ) χ (flipX w) C := by
  intro x hx t ht y hy
  rw [flipX,neg_add,← sub_eq_add_neg]
  exact hw _ (reflect_support ψ hx) t ht y hy

theorem leakage_reflect (a b κ : ℝ) (f : ℝ → ℂ) :
    leakage a b κ (reflect f) = leakage (-b) (-a) κ f := by
  have hs (u v : ℝ) : MeasurableSet (band u v κ)ᶜ := measurableSet_Icc.compl
  unfold leakage reflect
  rw [← Real.fourierInv_eq_fourier_comp_neg,← integral_indicator (hs a b),
    ← integral_indicator (hs (-b) (-a)),← integral_neg_eq_self
      ((band a b κ)ᶜ.indicator (fun r => ‖𝓕⁻ f r‖)) volume]
  apply integral_congr_ae
  refine Eventually.of_forall (fun r => ?_)
  have he : -r ∈ (band a b κ)ᶜ ↔ r ∈ (band (-b) (-a) κ)ᶜ := by
    simp only [band, mem_compl_iff,mem_Icc,neg_mul,neg_div,le_neg,neg_le]
    tauto
  simp only [indicator,Real.fourierInv_eq_fourier_neg,neg_neg]
  split_ifs <;> tauto

#print axioms Patch.flipX_patch
#print axioms Patch.flipX_dy
#print axioms Patch.flipX_dx
#print axioms Patch.flipX_dxx
#print axioms Patch.flipX_helm
#print axioms reflect_support
#print axioms BackStrip.reflect_eq
#print axioms leakage_reflect
end Helmholtz.Instability.P1Strip
