import Helmholtz.Data

/-!
Class C. Lemma 5.5, source/main.tex 1659–1663.
L² Young estimate for a nonnegative Fourier majorant and a unit atom.
The proof uses a scalar square completion and one Tonelli argument.
-/
noncomputable section
namespace Helmholtz.P1S5Young
open Helmholtz.Data MeasureTheory Filter
set_option maxHeartbeats 900000

variable {K g f : Plane → ℝ}

theorem average_square {x y A : ℝ} (hx : 0 ≤ x) (hK : ∀ z, 0 ≤ K z)
    (hg : ∀ z, 0 ≤ g z) (hi : Integrable K)
    (hi' : Integrable (fun z => K z * (g z)^2))
    (hA : A = 1 + ∫ z, K z) (h : x ≤ y + ∫ z, K z * g z) :
    x^2 ≤ A * (y^2 + ∫ z, K z * (g z)^2) := by
  have ha : 0 < A := hA.symm ▸ add_pos_of_pos_of_nonneg one_pos (integral_nonneg hK)
  have hb : 2*A*x * (∫ z, K z*g z) ≤
      x^2 * (∫ z, K z) + A^2 * (∫ z, K z*(g z)^2) := by
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add (hi.const_mul _) (hi'.const_mul _)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z =>
      mul_nonneg (by positivity) (mul_nonneg (hK z) (hg z)))
      ((hi.const_mul _).add (hi'.const_mul _)) (Eventually.of_forall ?_)
    intro z
    linarith only [mul_nonneg (hK z) (sq_nonneg (x-A*g z))]
  apply le_of_mul_le_mul_left _ ha
  have hc := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*A*x by positivity)
  have hd := congrArg (fun t : ℝ => t*x^2) hA
  linarith only [hb,hc,hd,sq_nonneg (x-A*y)]

theorem young (hK : ∀ z, 0 ≤ K z) (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)
    (hi : Integrable K) (hf' : Integrable (fun z => (f z)^2))
    (hg' : Integrable (fun z => (g z)^2))
    (h : ∀ z, f z ≤ g z + ∫ y, K y * g (z-y)) :
    (∫ z, (f z)^2) ≤ (1 + ∫ z, K z)^2 * ∫ z, (g z)^2 := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hc : Integrable (fun z => ∫ y, K y * (g (z-y))^2) :=
    hi.integrable_convolution L hg'
  have he : (∫ z, ∫ y, K y * (g (z-y))^2) =
      (∫ y, K y) * (∫ z, (g z)^2) := integral_convolution L hi hg'
  let A := 1 + ∫ z, K z
  refine (integral_mono_ae hf' ((hg'.add hc).const_mul A) ?_).trans ?_
  · filter_upwards [hi.ae_convolution_exists L hg'] with z hz
    exact average_square (hf z) hK (fun y => hg (z-y)) hi hz rfl (h z)
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hg' hc,he]
  unfold A
  exact le_of_eq (by ring)

#print axioms average_square
#print axioms young
end Helmholtz.P1S5Young
end
