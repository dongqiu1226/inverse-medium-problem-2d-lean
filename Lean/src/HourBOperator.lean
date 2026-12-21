import HourBColumns

/-! main.tex 1962–1972. The order of the two factors in the mixed
product is significant. Compute estimates for either order by conjugating
and transposing the arclength kernel. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Columns
open Helmholtz.Paper.Stationary Helmholtz.Data
open MeasureTheory Filter Set
open scoped Real ComplexConjugate
set_option maxHeartbeats 900000

variable {μ : Space} {ν : Edge} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {P Q W : Probe} {v : Scalar} {A B : ℝ}

theorem hs_nn (μ : Space) (ν : Edge) (P : Probe) : 0 ≤ hs μ ν P := Real.sqrt_nonneg _

theorem hs_sq (μ : Space) (ν : Edge) (P : Probe) :
    hs μ ν P ^ 2 = ∫ t, (∫ x, ‖P x t‖^2 ∂μ) ∂ν :=
  Real.sq_sqrt (integral_nonneg (fun _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _)))

theorem cross_symm (μ : Space) (ν : Edge) [IsFiniteMeasure ν] (P Q : Probe) :
    cross μ ν P Q = cross μ ν Q P := by
  have he (p : PairY) : bilinear μ P Q p = conj (bilinear μ Q P p.swap) := by
    rw [bilinear,bilinear,← integral_conjugate]
    apply integral_congr_ae
    filter_upwards with x
    simp [map_mul,mul_comm]
  unfold cross size
  simp_rw [he,Complex.norm_conj]
  exact congrArg Real.sqrt (integral_prod_swap (μ := ν) (ν := ν)
    (fun p => ‖bilinear μ Q P p‖^2))

theorem cross_sub (hp : finite P) (hq : finite Q) (hw : finite W) :
    cross μ ν P Q ≤ cross μ ν P W + cross μ ν P (W-Q) := by
  have he : bilinear μ P Q = bilinear μ P W - bilinear μ P (W-Q) := by
    funext q
    rw [Pi.sub_apply,bilinear,bilinear,bilinear,
      ← integral_sub (hp.product hw q) (hp.product (hw.diff hq) q)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.sub_apply]
    ring
  unfold cross
  rw [he]
  exact size_sub (hp.pairs hw) (hp.pairs (hw.diff hq))

theorem op_of_hs (hp : finite P) : op μ ν P (hs μ ν P) := by
  intro f hf
  have hm : Measurable (fun q : ℝ × Plane ↦ P q.2 q.1) := by
    obtain ⟨_,h⟩ := hp
    exact h.slice measurable_snd measurable_fst
  let u : ℝ → ℂ := fun t ↦ ∫ x, conj (P x t)*f x ∂μ
  have hu : Measurable u := by
    have he : u = fun t ↦ ∫ x, conj (P x t)*(hf.toLp f) x ∂μ := by
      funext t
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx]
    rw [he]
    have hm' := (conj_meas hm).mul ((Lp.stronglyMeasurable (hf.toLp f)).measurable.comp
      measurable_snd)
    exact hm'.stronglyMeasurable.integral_prod_right'.measurable
  have hb (t : ℝ) : ‖u t‖^2 ≤ (∫ x, ‖P x t‖^2 ∂μ) * (∫ x, ‖f x‖^2 ∂μ) :=
    pairing_square (hp.column t) hf
  have hi := (hp.square (μ:=μ) (ν:=ν)).mul_const (∫ x, ‖f x‖^2 ∂μ)
  have hi' : Integrable (fun t ↦ ‖u t‖^2) ν := by
    apply hi.mono' (hu.norm.pow_const 2).aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hb t
  rw [hs_sq,← integral_mul_const]
  exact integral_mono hi' hi hb

theorem op.weight (hp : op μ ν P A) (hv : Measurable v) (hb : ∀ x, |v x| ≤ B) :
    op μ ν (wt v P) (A*B) := by
  intro f hf
  let g := fun x ↦ (v x:ℂ)*f x
  have hgm : AEStronglyMeasurable g μ :=
    (Complex.continuous_ofReal.measurable.comp hv).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  have he (x : Plane) : ‖g x‖^2 ≤ B^2 * ‖f x‖^2 := by
    unfold g
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb x) _) (sq_nonneg _)
  have hF := ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).const_mul (B^2)
  have hG : Integrable (fun x ↦ ‖g x‖^2) μ := by
    apply hF.mono' (by simpa only [sq] using! hgm.norm.mul hgm.norm)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact he x
  have hgi := (memLp_two_iff_integrable_sq_norm hgm).mpr hG
  have heq (s : ℝ) : (∫ x, conj (wt v P x s)*f x ∂μ) = ∫ x, conj (P x s)*g x ∂μ := by
    apply integral_congr_ae
    filter_upwards with x
    simp only [wt,g,map_mul,Complex.conj_ofReal]
    ring
  simp_rw [heq]
  rw [mul_pow,mul_assoc,← integral_const_mul (B^2)]
  exact (hp g hgi).trans (mul_le_mul_of_nonneg_left (integral_mono hG hF he) (sq_nonneg _))

theorem cross_bound (hp : finite P) (hq : finite Q) (ha : 0 ≤ A) (hop : op μ ν P A) :
    cross μ ν P Q ≤ A*hs μ ν Q := by
  have hm : MemLp (bilinear μ P Q) 2 (ν.prod ν) := hp.pairs hq
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  unfold cross size
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg ha (hs_nn _ _ _),?_⟩
  rw [integral_prod_symm _ hi,mul_pow,hs_sq,← integral_const_mul]
  exact integral_mono hi.integral_prod_right (hq.square.const_mul (A^2))
    (fun t ↦ hop _ (hq.column t))

theorem cross_move (μ : Space) (ν : Edge) (v : Scalar) (P Q : Probe) :
    cross μ ν (wt v P) Q = cross μ ν P (wt v Q) := by
  have he : bilinear μ (wt v P) Q = bilinear μ P (wt v Q) := by
    funext p
    apply integral_congr_ae
    filter_upwards with x
    simp only [wt,map_mul,Complex.conj_ofReal]
    ring
  unfold cross
  rw [he]

theorem cross_adjoint (μ : Space) (ν : Edge) [IsFiniteMeasure ν] (v : Scalar) (P Q : Probe) :
    cross μ ν (wt v P) Q = cross μ ν (wt v Q) P := by
  rw [cross_move,cross_symm]

theorem replacements (hp : finite P) (hq : finite Q) (hw : finite W)
    (hv : Measurable v) (hb : ∀ x, |v x| ≤ B) :
    cross μ ν (wt v P) P ≤
      cross μ ν (wt v Q) W + cross μ ν (wt v Q) (W-Q) +
      cross μ ν (wt v Q) (Q-P) + cross μ ν (wt v P) (Q-P) := by
  refine (cross_sub (hp.weighted hv hb) hp hq).trans (add_le_add ?_ le_rfl)
  rw [cross_adjoint μ ν v P Q]
  exact (cross_sub (hq.weighted hv hb) hp hq).trans
    (add_le_add (cross_sub (hq.weighted hv hb) hq hw) le_rfl)

#print axioms cross_bound
#print axioms op_of_hs
#print axioms replacements
end Helmholtz.Simple.Upper.Columns
end
