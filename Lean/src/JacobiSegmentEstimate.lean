import ChordWeightedPhase

/- Sections 5.2 and 5.9. J is the scalar normal Jacobi field at time
td, divided by chord length L. Its initial slope becomes d/L and its
potential d²K(td). This estimate is for solutions of that ODE. The
geometric identification and WKB remainder are separate obligations. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Lines.Endpoint
open CircleChart

open BTwo Virial

def segmentEquation (J U V : ℝ → ℝ) (η : ℝ) : Prop :=
  J 0 = 0 ∧ |U 0 - 1| ≤ η ∧
    ∀ t ∈ seg, HasDerivAt J (U t) t ∧ HasDerivAt U (-(V t*J t)) t ∧ |V t| ≤ η

theorem scalar_increment {g v : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ t ∈ seg, HasDerivAt g (v t) t ∧ |v t| ≤ M) {t : ℝ} (ht : t ∈ seg) :
    |g t - g 0| ≤ M := by
  have hf (u : ℝ) (hu : u ∈ seg) := (h u hu).1.differentiableAt
  have hb (u : ℝ) (hu : u ∈ seg) : ‖deriv g u‖ ≤ M := by
    rw [(h u hu).1.deriv,Real.norm_eq_abs]
    exact (h u hu).2
  have hi : (0:ℝ) ∈ seg := ⟨le_rfl,zero_le_one⟩
  have he := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le hf hb hi ht
  rw [Real.norm_eq_abs,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] at he
  exact he.trans (mul_le_of_le_one_right hm ht.2)

theorem jacobi_uniform {J U V : ℝ → ℝ} {η : ℝ}
    (he : segmentEquation J U V η) (hs : η ≤ 1/8) :
    (∀ t ∈ seg, |J t| ≤ 2) ∧ (∀ t ∈ seg, |U t-1| ≤ 3*η) ∧
      ∀ t ∈ seg, |J t-t| ≤ 3*η := by
  obtain ⟨h₀,h₁,h⟩ := he
  have hp := (abs_nonneg _).trans h₁
  have hc : ContinuousOn (fun t => |J t|) seg :=
    fun t ht => (h t ht).1.continuousAt.abs.continuousWithinAt
  obtain ⟨s,hs',hmax⟩ := (isCompact_Icc : IsCompact seg).exists_isMaxOn
    (show seg.Nonempty from ⟨0,le_rfl,zero_le_one⟩) hc
  have hU (t : ℝ) (ht : t ∈ seg) : |U t-1| ≤ η*|J s| + η := by
    have hb : |U t-U 0| ≤ η*|J s| := by
      refine scalar_increment (g := U) (v := fun u => -(V u*J u)) (by positivity) ?_ ht
      intro u hu
      refine ⟨(h u hu).2.1,?_⟩
      rw [abs_neg,abs_mul]
      exact mul_le_mul (h u hu).2.2 (hmax hu) (abs_nonneg _) hp
    exact (abs_sub_le _ (U 0) _).trans (add_le_add hb h₁)
  have hb : |J s| ≤ η*|J s| + η + 1 := by
    have hv (t : ℝ) (ht : t ∈ seg) : |U t| ≤ η*|J s| + η + 1 := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (hU t ht)).1,(abs_le.mp (hU t ht)).2]
    simpa only [h₀,sub_zero] using scalar_increment
      (g := J) (v := U) (by positivity : 0 ≤ η*|J s| + η + 1)
      (fun u hu => ⟨(h u hu).1,hv u hu⟩) hs'
  have hj : |J s| ≤ 2 := by linarith [mul_le_mul_of_nonneg_right hs (abs_nonneg (J s))]
  have hu (t : ℝ) (ht : t ∈ seg) : |U t-1| ≤ 3*η := by
    linarith [hU t ht,mul_le_mul_of_nonneg_left hj hp]
  refine ⟨fun t ht => (show |J t| ≤ |J s| from hmax ht).trans hj,hu,?_⟩
  intro t ht
  have hd := scalar_increment (g := fun s => J s-s) (v := fun s => U s-1)
    (by positivity : 0 ≤ 3*η) (fun u hu' => ⟨(h u hu').1.sub (hasDerivAt_id' u),hu u hu'⟩) ht
  simpa only [h₀,sub_zero] using hd

theorem jacobi_amplitude {J U V : ℝ → ℝ} {η : ℝ}
    (he : segmentEquation J U V η) (hs : η ≤ 1/8) :
    1/2 ≤ J 1 ∧ |1/Real.sqrt (J 1)-1| ≤ 6*η := by
  have hb := (jacobi_uniform he hs).2.2 1 ⟨zero_le_one,le_rfl⟩
  have hj : 1/2 ≤ J 1 := by linarith [(abs_le.mp hb).1]
  have hp := (abs_nonneg _).trans he.2.1
  let y := Real.sqrt (J 1)
  have hy : y^2 = J 1 := Real.sq_sqrt (by linarith)
  have hl : 1/2 ≤ y := by nlinarith [show 0 ≤ y from Real.sqrt_nonneg _]
  have hu : |1-y| ≤ 3*η := by
    have h₁ : |1-y| * (1+y) = |J 1 - 1| := by
      rw [← abs_of_pos (by linarith : 0 < 1+y),← abs_mul,abs_sub_comm (J 1)]
      congr 1
      linarith
    exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith : 1 ≤ 1+y)).trans
      (h₁.trans_le hb)
  have hy' : 0 < y := by linarith
  refine ⟨hj,?_⟩
  change |1/y-1| ≤ _
  rw [div_sub_one hy'.ne',abs_div,abs_of_pos hy',div_le_iff₀ hy']
  linarith [mul_le_mul_of_nonneg_left hl hp]

#print axioms scalar_increment
#print axioms jacobi_uniform
#print axioms jacobi_amplitude
end Helmholtz.Concentration.Lines.Endpoint
end
