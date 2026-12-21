import Helmholtz.P1S4MaskMass

/-! Lemma 4.7, C. The physical output mask is uniformly
Lipschitz in the sup norm, with a constant independent of h. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Mode Helmholtz.P1S4Mask
open scoped Real SchwartzMap
namespace Helmholtz.P1S4Actual

variable {β : 𝓢(Plane,ℂ)} {h A B : ℝ} {f g : Func}

theorem row_test (hh : 0 < h) (β : 𝓢(Plane,ℂ)) (x : Plane) (hf : Measurable f)
    (ha : ∀ u, ‖f u‖ ≤ A) :
    Integrable (fun y => row (mask β h) x y * f y) ∧
      ‖output (mask β h) f x‖ ≤ maskCost β * A := by
  obtain ⟨hi,he⟩ := row_mass hh β x
  have h₁ (y) : ‖row (mask β h) x y * f y‖ ≤ ‖row (mask β h) x y‖ * A := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ha y) (norm_nonneg _)
  have h₂ := hi.norm.mul_const A
  exact ⟨h₂.mono' (hi.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall h₁),(norm_integral_le_integral_norm _).trans
      ((integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) h₂
        (Eventually.of_forall h₁)).trans_eq (by rw [integral_mul_const,he]))⟩

theorem row_lip (hh : 0 < h) (β : 𝓢(Plane,ℂ)) (x : Plane)
    (hf : Measurable f) (hg : Measurable g) (ha : ∀ u, ‖g u‖ ≤ A)
    (hb : ∀ u, ‖f u-g u‖ ≤ B) :
    ‖output (mask β h) f x - output (mask β h) g x‖ ≤ maskCost β * B := by
  have hu (y) : ‖f y‖ ≤ B+A := (norm_le_norm_sub_add (f y) (g y)).trans
    (add_le_add (hb y) (ha y))
  have h₁ := (row_test hh β x hf hu).1
  have h₂ := (row_test hh β x hg ha).1
  rw [output,output,← integral_sub h₁ h₂]
  simp_rw [← mul_sub]
  exact (row_test hh β x (hf.sub hg) hb).2

theorem right_measurable {H : Plane → Func} (hc : Continuous (Function.uncurry H))
    (hh : 0 < h) (β : 𝓢(Plane,ℂ)) (y : Plane) : Measurable (right (mask β h) H y) := by
  have hm : Continuous (fun p : Pair => row (mask β h) p.2 y * H p.1 p.2) :=
    ((row_continuous β hh).comp (continuous_snd.prodMk continuous_const)).mul hc
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

#print axioms row_test
#print axioms row_lip
#print axioms right_measurable
end Helmholtz.P1S4Actual
end
