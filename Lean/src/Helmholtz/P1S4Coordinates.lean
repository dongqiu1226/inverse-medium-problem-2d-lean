import Helmholtz.P1S4ShiftBound
import Helmholtz.P1S4PointDiff

/-! Lemma 4.4, C. Combine two directional derivative bounds
into the weighted estimates that enter the resolvent argument. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Mean
open Helmholtz.P1S4Resolvent
open scoped Real SchwartzMap
namespace Helmholtz.P1S4Centered

def axis (i : Fin 2) : Plane := EuclideanSpace.single i 1

theorem axis_norm (i : Fin 2) : ‖axis i‖ = 1 := by
  rw [axis,PiLp.norm_single,norm_one]

theorem sum_axis (x : Plane) :
    ‖x‖ ≤ |inner ℝ x (axis 0)| + |inner ℝ x (axis 1)| := by
  simp only [axis,EuclideanSpace.inner_single_right,conj_trivial,one_mul]
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
  apply Real.sqrt_le_iff.mpr
  simp only [Real.norm_eq_abs]
  exact ⟨by positivity,by nlinarith [mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]⟩

theorem both (w : 𝓢(Plane,ℂ)) (p x : Plane) :
    ‖x-p‖ * ‖(𝓕⁻ w) x‖ ≤ ‖(𝓕⁻ (shift w p (axis 0))) x‖ +
      ‖(𝓕⁻ (shift w p (axis 1))) x‖ := by
  rw [norm_inverse,norm_inverse,← add_mul,← mul_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (sum_axis _).trans (le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three]))

variable {u : State} {w : 𝓢(Plane,ℂ)} {p : Plane} {r A : ℝ}

theorem moments (hw : ∀ i, Supported (shift w p (axis i)) r A)
    (hr : 0 < r) (hu : ⇑u =ᵐ[volume] ⇑(𝓕⁻ w : 𝓢(Plane,ℂ))) :
    Moment p u (2 * (A * (r*Real.sqrt unitArea))) ∧
      SupMoment p u (2 * (A * P1S4Mean.area r)) := by
  obtain ⟨v,hv,h₁⟩ := (hw 0).inv_l2 hr
  obtain ⟨z,hz,h₂⟩ := (hw 1).inv_l2 hr
  let b := fun x : Plane => (‖x-p‖:ℂ) * u x
  have h (x) : ‖b x‖ = ‖x-p‖ * ‖u x‖ := by simp [b]
  have he : ∀ᵐ x ∂volume, ‖b x‖ ≤ ‖‖v x‖+‖z x‖‖ := by
    filter_upwards [hu,hv,hz] with x hx hy ht
    rw [h,hx,hy,ht,Real.norm_of_nonneg (by positivity)]
    exact both _ _ _
  have hm : MemLp b 2 volume := by
    refine ((Lp.memLp v).norm.add (Lp.memLp z).norm).mono ?_ he
    exact (show Continuous (fun x : Plane => (‖x-p‖:ℂ)) by fun_prop).aestronglyMeasurable.mul
      (Lp.memLp u).aestronglyMeasurable
  constructor
  · refine ⟨hm.toLp b,?_,?_⟩
    · rw [Lp.norm_toLp]
      have hn := eLpNorm_mono_ae (p:=2) (g:=fun x => ‖v x‖+‖z x‖) he
      refine (ENNReal.toReal_mono ((Lp.memLp v).norm.add (Lp.memLp z).norm).eLpNorm_ne_top hn).trans ?_
      rw [two_mul]
      refine le_trans ?_ (add_le_add h₁ h₂)
      refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨(Lp.memLp v).norm.eLpNorm_ne_top,(Lp.memLp z).norm.eLpNorm_ne_top⟩)
        (eLpNorm_add_le (p:=2) (Lp.memLp v).norm.aestronglyMeasurable
          (Lp.memLp z).norm.aestronglyMeasurable (by norm_num))).trans_eq ?_
      rw [ENNReal.toReal_add (Lp.memLp v).norm.eLpNorm_ne_top
        (Lp.memLp z).norm.eLpNorm_ne_top,eLpNorm_norm,eLpNorm_norm,Lp.norm_def,Lp.norm_def]
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx,h]
  filter_upwards [hu] with x hx
  rw [hx,two_mul]
  exact (both w p x).trans (add_le_add ((hw 0).inv_bound hr x) ((hw 1).inv_bound hr x))

#print axioms axis_norm
#print axioms sum_axis
#print axioms both
#print axioms moments
end Helmholtz.P1S4Centered
end
