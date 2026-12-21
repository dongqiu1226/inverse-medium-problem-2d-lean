import Helmholtz.P1S4Area
import Helmholtz.P1S4Regular
import Helmholtz.P1S4Param

/-! Lemma 4.4, C. On the regular level the speed divided by the
coarea denominator simplifies to n/(2 |1+r exp(iθ)|²). -/
noncomputable section
open Set MeasureTheory Helmholtz.Data Helmholtz.ShortSymbol
open Helmholtz.P1S4Regular
namespace Helmholtz.P1S4Circle

def weight (m n : ℝ) (θ : ℝ) : ℝ :=
  n / (2 * ‖circleMap 1 (Real.sqrt (n / m)) θ‖^2)

def amplitude (b d : Symbol) (χ : ℝ → ℝ) (m n : ℝ) (x ζ : Plane) (θ : ℝ) : ℝ :=
  let ξ := param ζ (Real.sqrt (n / m)) θ
  b x ξ * d x (ζ-ξ) * χ (‖ξ‖^2/m) * χ (‖ζ-ξ‖^2/n) * weight m n θ

variable {m n : Plane → ℝ} {x ζ : Plane} {r a θ : ℝ}

theorem speed_jac (hm : 0 < m x) (hn : 0 < n x) (hz : ζ ≠ 0) (ha : 0 < a)
    (hθ : θ ∈ good (Real.sqrt (n x / m x)) a) :
    speed ζ (Real.sqrt (n x / m x)) θ /
      jac m n x ζ (param ζ (Real.sqrt (n x / m x)) θ) = weight (m x) (n x) θ := by
  have hp := norm_pos_iff.mpr hz
  have ht := ha.trans_le hθ.2
  have hh : Real.sqrt (n x / m x) * Real.sqrt (m x*n x) = n x := by
    rw [← Real.sqrt_mul (by positivity)]
    have h : n x / m x * (m x * n x) = (n x)^2 := by field_simp
    rw [h,Real.sqrt_sq hn.le]
  rw [speed,abs_of_pos (by positivity),weight,P1S4Coarea.jac_identity hm hn
    (on_level hm hn ha hθ)]
  field_simp
  simpa only [mul_comm (m x) (n x)] using hh

theorem integral_chart (hz : ζ ≠ 0) (hr : 0 < r) (ha : 0 < a)
    {g : Plane → ℝ} (hg : Measurable g) :
    ∫ y in param ζ r '' chart r a, g y ∂P1S4Arc.H =
      ∫ θ in chart r a, speed ζ r θ * g (param ζ r θ) := by
  have hfm : Measurable (param ζ r) := by
    exact coord.symm.continuous.measurable.comp
      (measurable_const.div (continuous_circleMap 1 r).measurable)
  have hvm : Measurable (speed ζ r) :=
    measurable_const.div ((continuous_circleMap _ _).norm.measurable.pow_const 2)
  refine P1S4Arc.integrate (compact_good r a) inter_subset_left (measurable_chart r a)
    (injective hz hr) (lip ha).continuousOn hfm ?_ hvm hg
  intro θ hθ
  have hp := norm_pos_iff.mpr hz
  have ht := ha.trans_le hθ.2
  refine ⟨?_,?_,speed_formula ζ r θ (norm_pos_iff.mp ht)⟩
  · exact continuousAt_const.div ((continuous_circleMap _ _).norm.continuousAt.pow 2)
      (by positivity)
  · unfold speed
    positivity

variable {b d : Symbol} {χ : ℝ → ℝ} {l R c A : ℝ}

theorem active_angle (w : Window b d χ l R c A) (hR : 0 < R) {m n : ℝ}
    (h : amplitude b d χ m n x ζ θ ≠ 0) :
    l*c ≤ ‖ζ‖ ∧ (l*c)/R ≤ ‖circleMap 1 (Real.sqrt (n / m)) θ‖ := by
  let r := Real.sqrt (n / m)
  let ξ := param ζ r θ
  change b x ξ * d x (ζ-ξ) * χ (‖ξ‖^2/m) * χ (‖ζ-ξ‖^2/n) * weight m n θ ≠ 0 at h
  have hb : b x ξ ≠ 0 := fun hb => h (by simp [hb])
  have hd : d x (ζ-ξ) ≠ 0 := fun hd => h (by simp [hd])
  obtain ⟨hl,hu,hη,hg⟩ := w.annuli _ _ _ hb hd
  have hz := P1S4Coarea.avoid_zero w.lower w.angle hl hη hg
  rw [add_sub_cancel] at hz
  have hp := w.lower.trans_le hl
  have he : coord ξ = coord ζ / circleMap 1 r θ := coord.apply_symm_apply _
  have hne : circleMap 1 r θ ≠ 0 := by
    intro hne
    rw [hne,div_zero] at he
    exact (norm_pos_iff.mp hp) (by simpa using he)
  have hq := congrArg norm ((eq_div_iff hne).mp he)
  rw [norm_mul,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map] at hq
  exact ⟨hz,(div_le_iff₀ hR).mpr (hz.trans (hq.symm.le.trans (by
    rw [mul_comm ‖ξ‖]; exact mul_le_mul_of_nonneg_left hu (norm_nonneg (circleMap 1 r θ)))))⟩

#print axioms speed_jac
#print axioms integral_chart
#print axioms active_angle
end Helmholtz.P1S4Circle
end
