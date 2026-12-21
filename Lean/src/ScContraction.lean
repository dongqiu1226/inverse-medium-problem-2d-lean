import ScAngularMarginal

/-!
Lemma 4.7. A Hilbert–Schmidt estimate of the tested product
from a single column bound and the opposite field's spatial
L² row norm. Both choices of the column factor are available.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


variable {r s : RowFamily} {A B : ℝ} {e : ℕ → CircleL2}

theorem absolute_row {H : Type*} [NormedAddCommGroup H] {r : Plane → H}
    (hr : boundedRow r) (ha : 0 ≤ A) (hh : (∫ x, ‖r x‖^2) ≤ A^2) :
    ∃ f : Signal, ‖f‖ ≤ A ∧ ∀ᵐ x ∂(volume : Measure Plane), f x = (‖r x‖:ℂ) := by
  let g := fun x ↦ (‖r x‖:ℂ)
  have hg : AEStronglyMeasurable g volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hr.1.norm
  have he (x : Plane) : ‖g x‖ = ‖r x‖ := by simp [g]
  have hl : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hg]
    simp only [he]
    exact hr.2
  let f : Signal := hl.toLp _
  have hf : (f : Plane → ℂ) =ᵐ[volume] g := hl.coeFn_toLp
  refine ⟨f,?_,hf⟩
  apply le_of_sq_le_sq _ ha
  rw [signal_energy]
  refine le_trans ?_ hh
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  rw [hx,he]

theorem row_cauchy {H G : Type*} [NormedAddCommGroup H] [NormedAddCommGroup G]
    {r : Plane → H} {s : Plane → G}
    (hr : boundedRow r) (hs : boundedRow s)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h1 : (∫ x, ‖r x‖^2) ≤ A^2) (h2 : (∫ x, ‖s x‖^2) ≤ B^2) :
    Integrable (fun x ↦ ‖r x‖*‖s x‖) ∧ (∫ x, ‖r x‖*‖s x‖) ≤ A*B := by
  obtain ⟨f,hf,hf'⟩ := absolute_row hr ha h1
  obtain ⟨g,hg,hg'⟩ := absolute_row hs hb h2
  have hi := L2.integrable_inner (𝕜 := ℂ) f g
  have he : (fun x : Plane ↦ (inner ℂ (f x) (g x)).re) =ᵐ[volume]
      fun x ↦ ‖r x‖*‖s x‖ := by
    filter_upwards [hf',hg'] with x hx hy
    change (g x * conj (f x)).re = _
    rw [hx,hy,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re,mul_comm]
  refine ⟨hi.re.congr he,?_⟩
  rw [← integral_congr_ae he]
  change (∫ x, Complex.reCLM (inner ℂ (f x) (g x))) ≤ _
  rw [Complex.reCLM.integral_comp_comm hi,← L2.inner_def]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul hf hg (norm_nonneg _) ha))

def angularContraction (rev : Bool) (r s : RowFamily) :=
  ∫ x : Plane, orderedTensor rev (r x) (s x)

set_option maxHeartbeats 800000 in
theorem contraction_integrable (hr : boundedRow r) (hs : boundedRow s) (rev : Bool) :
    Integrable (fun x ↦ orderedTensor rev (r x) (s x)) := by
  have hc : Continuous (fun z : CircleL2 × CircleL2 ↦ orderedTensor rev z.1 z.2) := by
    cases rev
    · exact tensor_continuous
    · exact tensor_continuous.comp (continuous_snd.prodMk continuous_fst)
  have hi := (hr.2.add hs.2)
  refine hi.mono' (hc.comp_aestronglyMeasurable (hr.1.prodMk hs.1)) ?_
  filter_upwards with x
  change ‖orderedTensor rev (r x) (s x)‖ ≤ ‖r x‖^2 + ‖s x‖^2
  rw [ordered_norm]
  nlinarith [sq_nonneg (‖r x‖-‖s x‖),sq_nonneg ‖r x‖,sq_nonneg ‖s x‖]


theorem contraction_bound (he : circleBasis e) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hr : boundedRow r) (hs : boundedRow s) (hc : ColumnBound r A)
    (h2 : (∫ x, ‖s x‖^2) ≤ B^2) (rev : Bool) :
    ‖angularContraction rev r s‖ ≤ A*B := by
  let z := angularContraction rev r s
  obtain ⟨hi,h1⟩ := marginal_contraction he hr hc rev z
  have hrow : boundedRow (fun x ↦ tensorDual rev z (r x)) :=
    ⟨(tensor_dual_continuous rev z).comp_aestronglyMeasurable hr.1,hi⟩
  obtain ⟨hp,hs'⟩ := row_cauchy hrow hs
    (mul_nonneg ha (norm_nonneg z)) hb (by rwa [mul_pow]) h2
  have hg := contraction_integrable hr hs rev
  have hm := ((innerSL ℂ z).restrictScalars ℝ).integral_comp_comm hg
  have hI : Integrable (fun x ↦ inner ℂ z (orderedTensor rev (r x) (s x))) :=
    ((innerSL ℂ z).restrictScalars ℝ).integrable_comp hg
  have hu : ‖z‖^2 ≤ A*‖z‖*B := by
    have hz : ‖inner ℂ z z‖ = ‖z‖^2 := by rw [inner_self_eq_norm_sq_to_K]; simp
    rw [← hz]
    change ‖((innerSL ℂ z).restrictScalars ℝ) (∫ x : Plane,
      orderedTensor rev (r x) (s x))‖ ≤ _
    rw [← hm]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono hI.norm hp ?_).trans hs')
    intro x
    dsimp only
    rw [← tensor_duality]
    exact norm_inner_le_norm _ _
  change ‖z‖ ≤ _
  rcases (norm_nonneg z).eq_or_lt with h | h
  · rw [← h]
    positivity
  rw [sq,show A*‖z‖*B = (A*B)*‖z‖ by ring] at hu
  exact le_of_mul_le_mul_right hu h

#print axioms absolute_row
#print axioms row_cauchy
#print axioms contraction_integrable
#print axioms contraction_bound

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
