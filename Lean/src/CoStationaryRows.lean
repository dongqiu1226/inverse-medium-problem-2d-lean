import CoStationaryForm

/-! Lemma 5.7. Derive both L² × L² and L¹ × L∞ estimates with the
same Schur constant. No smoothness of v is used. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal ComplexConjugate
namespace Helmholtz.Paper.Stationary
open Helmholtz.Concentration
open Helmholtz.Concentration.LocalResolvent (rowCap absForm absolute_estimate)
open Helmholtz.Paper.Schur

variable {R D : ℝ} {W E : PairX → ℝ}

theorem positive_row_integral {f : Scalar} (hf : Measurable f)
    (hi : Integrable f (interior R)) (hn : ∀ x, 0 ≤ f x)
    (hw : Measurable W) (hp : ∀ q, 0 ≤ W q) (hc : rowCap (interior R) W D) :
    Integrable (fun q : PairX ↦ f q.1 * W q) ((interior R).prod (interior R)) ∧
    (∫ q : PairX, f q.1 * W q ∂(interior R).prod (interior R)) ≤
      D * ∫ x, f x ∂interior R := by
  let H := fun q : PairX ↦ f q.1 * W q
  have hm : AEStronglyMeasurable H ((interior R).prod (interior R)) :=
    ((hf.comp measurable_fst).mul hw).aestronglyMeasurable
  have hz (q : PairX) : 0 ≤ H q := mul_nonneg (hn _) (hp _)
  have hu : ∀ᵐ x ∂interior R, (∫ y, H (x,y) ∂interior R) ≤ D*f x := by
    filter_upwards [hc] with x hx
    simp only [H,integral_const_mul]
    rw [mul_comm D]
    exact mul_le_mul_of_nonneg_left hx.2 (hn x)
  have hnorm (q : PairX) : ‖H q‖ = H q := by rw [Real.norm_eq_abs,abs_of_nonneg (hz q)]
  have ha : Integrable H ((interior R).prod (interior R)) := by
    apply (integrable_prod_iff hm).2
    constructor
    · filter_upwards [hc] with x hx
      exact hx.1.const_mul (f x)
    simp_rw [hnorm]
    apply (hi.const_mul D).mono' hm.integral_prod_right'
    filter_upwards [hu] with x hx
    rwa [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun y ↦ hz (x,y)))]
  refine ⟨ha,?_⟩
  rw [integral_prod H ha,← integral_const_mul]
  exact integral_mono_ae ha.integral_prod_left (hi.const_mul D) hu

theorem real_square_rows (hw : Measurable W) (hp : ∀ q, 0 ≤ W q) (hd : 0 ≤ D)
    (hc : rowCap (interior R) W D) (hs : ∀ q, W q.swap = W q)
    {v : Scalar} (hv : Measurable v) (hi : Integrable (fun x ↦ v x ^ 2)) :
    Integrable (fun q : PairX ↦ |v q.1*v q.2| * W q) ((interior R).prod (interior R)) ∧
    (∫ q : PairX, |v q.1*v q.2| * W q ∂(interior R).prod (interior R)) ≤
      D * ∫ x, v x ^ 2 := by
  let f := fun x ↦ (v x:ℂ)
  have hν : rowCap (interior R) (fun q ↦ W q.swap) D := by
    rw [show (fun q ↦ W q.swap) = W from funext hs]
    exact hc
  have hif : Integrable (fun x ↦ ‖f x‖^2) (interior R) := by
    simpa only [f,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
      (hi.restrict (s:=ball (0:Plane) R))
  obtain ⟨ha,hb⟩ := absolute_estimate (f:=f) hw hp hd hc hν
    (Complex.continuous_ofReal.measurable.comp hv) hif
  have eq : (fun q : PairX ↦ |v q.1*v q.2| * W q) = absForm W f := by
    funext q
    simp only [absForm,f,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    ring
  rw [eq]
  refine ⟨ha,hb.trans (mul_le_mul_of_nonneg_left ?_ hd)⟩
  simp only [f,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact setIntegral_le_integral hi (Eventually.of_forall fun x ↦ sq_nonneg _)

theorem quadratic_rows (hw : Measurable W) (hp : ∀ q, 0 ≤ W q) (hd : 0 ≤ D)
    (hc : rowCap (interior R) W D) (hs : ∀ q, W q.swap = W q)
    (hm : Measurable E) (he : dominated R E W) (v : TestL2) :
    finiteForm R E v v ∧ |pairing (interior R) E v v| ≤ D * ‖v‖^2 := by
  have hv := (Lp.stronglyMeasurable v).measurable
  obtain ⟨hi,hv'⟩ := lp_square v
  obtain ⟨hf,hb⟩ := real_square_rows hw hp hd hc hs hv hi
  obtain ⟨h₁,h₂⟩ := form_major hm hv hv hf
    (he.ae.mono fun q h ↦ mul_le_mul_of_nonneg_left h (abs_nonneg _))
  rw [hv'] at hb
  exact ⟨h₁,h₂.trans hb⟩

#print axioms positive_row_integral
#print axioms real_square_rows
#print axioms quadratic_rows
end Helmholtz.Paper.Stationary
end
