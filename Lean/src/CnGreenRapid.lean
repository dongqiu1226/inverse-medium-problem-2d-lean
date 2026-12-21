import CnGreenCoefficient
import CnGeometricLoss

/-!
Lemma 2.3, second assertion. Intermediate propagation radius a strictly between
the source disk and the observation circle. The exponential rate and its
conversion to every real power are fixed before k, z, and the angular mode.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison


open Helmholtz.Optimality.AngularParity.Disk.Wide

def scaleLoss (a q : ℝ) := 1/(2*Real.sqrt ((1-splitRatio q)*a))

theorem ratio_less {q : ℝ} (hq : q < 1) : splitRatio q < 1 := by
  unfold splitRatio buffer
  linarith

theorem scale_positive {a q : ℝ} (ha : 0 < a) (hq : q < 1) : 0 < scaleLoss a q :=
  one_div_pos.mpr (mul_pos (by norm_num)
    (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr (ratio_less hq)) ha)))

theorem rescale {a k q : ℝ} (hk : 0 < k) (ha : 0 < a) (hq : q < 1) (u : ℝ) :
    Real.sqrt k * (2/Real.sqrt ((1-splitRatio q)*(k*a))*u/4) = scaleLoss a q*u := by
  have he : 0 < (1-splitRatio q)*a := mul_pos (sub_pos.mpr (ratio_less hq)) ha
  rw [show (1-splitRatio q)*(k*a) = k*((1-splitRatio q)*a) by ring,
    Real.sqrt_mul hk.le,scaleLoss]
  field_simp
  <;> ring

theorem green_geometric {H : Profile} (h : Nicholson H) {a b k : ℝ}
    (ha : 1 < a) (hab : a < b) (hk : 0 < k) (hg : InteriorGraf H k b)
    {z : Plane} (hz : ‖z‖ ≤ 1) {j : ℤ} (hj : a*k < (j.natAbs:ℝ)) :
    ‖normalized (kernelLine H k b z) j‖ ≤
      scaleLoss a (1/a) * geometric (1/a)^j.natAbs := by
  have ha₀ := zero_lt_one.trans ha
  have hq : 1/a < 1 := (div_lt_iff₀ ha₀).mpr (by simpa using ha)
  have hs : splitRatio (1/a)*(k*a) ≤ ((-j).natAbs:ℝ) := by
    rw [Int.natAbs_neg]
    exact (mul_le_of_le_one_left (mul_pos hk ha₀).le (ratio_less hq).le).trans
      (by rw [mul_comm]; exact hj.le)
  have hz' : ‖z‖ ≤ 1/a*a := by rw [div_mul_cancel₀ _ ha₀.ne']; exact hz
  have hc := compare_product h (by positivity) hq hk ha₀ hab.le hz' (-j) hs
  rw [Int.natAbs_neg] at hc
  rw [kernel_column hg (hz.trans_lt (ha.trans hab)),← rescale hk ha₀ hq]
  exact mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _)

theorem green_rapid {H : Profile} (h : Nicholson H) {a b L : ℝ}
    (ha : 1 < a) (hab : a < b) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 0 < k → InteriorGraf H k b →
      ∀ z : Plane, ‖z‖ ≤ 1 → ∀ j : ℤ, a*k < (j.natAbs:ℝ) →
        ‖normalized (kernelLine H k b z) j‖ ≤ C * (k+j.natAbs:ℝ)^(-L) := by
  have ha₀ := zero_lt_one.trans ha
  have hq : 1/a < 1 := (div_lt_iff₀ ha₀).mpr (by simpa using ha)
  have hc := scale_positive ha₀ hq
  refine ⟨scaleLoss a (1/a)*loss (geometric (1/a)) L,mul_pos hc (loss_positive _ _),?_⟩
  intro k hk hg z hz j hj
  have hn : k ≤ (j.natAbs:ℝ) := (le_mul_of_one_le_left hk.le ha.le).trans hj.le
  have he := geometric_loss (geometric_pos (1/a)) (geometric_lt (by positivity) hq) hL hk hn
  rw [mul_assoc]
  exact (green_geometric h ha hab hk hg hz hj).trans (mul_le_mul_of_nonneg_left he hc.le)

#print axioms ratio_less
#print axioms scale_positive
#print axioms rescale
#print axioms green_geometric
#print axioms green_rapid

end Helmholtz.Direct.Comparison
end
