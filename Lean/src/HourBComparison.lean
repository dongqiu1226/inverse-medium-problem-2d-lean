import HourBAnalysis
import Helmholtz.Synthesis

/-! main.tex 1461–1474. Compare the two angular measures before composing
the two source maps. Only the weighted product uses two distinct media. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Columns
open Helmholtz.Paper.Stationary Helmholtz.Data
open MeasureTheory Filter Set
open scoped Real ComplexConjugate
set_option maxHeartbeats 1300000

def compare (μ : Space) (ν τ : Edge) (P U : Probe) (A : ℝ) :=
  ∀ f : Plane → ℂ, MemLp f 2 μ →
    (∫ s, ‖adjointColumn μ P f s‖^2 ∂ν) ≤ A^2*(∫ s, ‖adjointColumn μ U f s‖^2 ∂τ)

def mixedSize (μ : Space) (ν τ : Edge) (P Q : Probe) :=
  size (ν.prod τ) (bilinear μ P Q)

variable {μ : Space} {ν τ γ : Edge} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure τ] [IsFiniteMeasure γ] {P Q U W : Probe} {v : Scalar} {A B : ℝ}

theorem compare.operator (hc : compare μ ν τ P U A) (hu : op μ τ U B) :
    op μ ν P (A*B) := by
  intro f hf
  rw [mul_pow,mul_assoc]
  exact (hc f hf).trans (mul_le_mul_of_nonneg_left (hu f hf) (sq_nonneg _))

theorem finite.mixed (hp : finite P) (hq : finite Q) :
    Integrable (fun q ↦ ‖bilinear μ P Q q‖^2) (ν.prod τ) := by
  obtain ⟨A,hA⟩ := hp
  obtain ⟨B,hB⟩ := hq
  have hm : Measurable (fun p : PairY × Plane ↦ conj (P p.2 p.1.1)*Q p.2 p.1.2) :=
    (conj_meas (hA.slice measurable_snd (measurable_fst.comp measurable_fst))).mul
      (hB.slice measurable_snd (measurable_snd.comp measurable_fst))
  have hf : Measurable (bilinear μ P Q) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp
  apply bounded_L2 (A:=∫ _x : Plane, A*B ∂μ) hf
  intro q
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (finite.product ⟨A,hA⟩ ⟨B,hB⟩ q).norm (integrable_const _)
  intro x
  simp only [norm_mul,Complex.norm_conj]
  exact mul_le_mul (hA.2 x _) (hB.2 x _) (norm_nonneg _) ((norm_nonneg _).trans (hA.2 x q.1))

theorem compare.pair (hc : compare μ ν τ P U A) (ha : 0 ≤ A) (hp : finite P)
    (hu : finite U) (hq : finite Q) :
    mixedSize μ ν γ P Q ≤ A*mixedSize μ τ γ U Q := by
  have hi := hp.mixed (μ:=μ) (ν:=ν) (τ:=γ) hq
  have hj := hu.mixed (μ:=μ) (ν:=τ) (τ:=γ) hq
  unfold mixedSize size
  rw [integral_prod_symm _ hi,integral_prod_symm _ hj]
  conv_rhs => lhs; rw [← Real.sqrt_sq ha]
  rw [← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [← integral_const_mul]
  exact integral_mono hi.integral_prod_right (hj.integral_prod_right.const_mul _)
    (fun t ↦ hc _ (hq.column t))

theorem swap_weight (μ : Space) (ν τ : Edge) [IsFiniteMeasure ν] [IsFiniteMeasure τ] (v : Scalar) (P Q : Probe) :
    mixedSize μ ν τ P (wt v Q) = mixedSize μ τ ν Q (wt v P) := by
  have he (q : PairY) : bilinear μ P (wt v Q) q =
      conj (bilinear μ Q (wt v P) q.swap) := by
    rw [bilinear,bilinear,← integral_conjugate]
    apply integral_congr_ae
    filter_upwards with x
    simp only [wt,map_mul,Complex.conj_ofReal,starRingEnd_self_apply,Prod.fst_swap,Prod.snd_swap]
    ring
  unfold mixedSize size
  simp_rw [he,Complex.norm_conj]
  exact congrArg Real.sqrt (integral_prod_swap (μ := τ) (ν := ν)
    (fun p => ‖bilinear μ Q (wt v P) p‖^2))

theorem compare.both (h₁ : compare μ ν τ P U A) (h₂ : compare μ ν τ Q W A)
    (ha : 0 ≤ A) (hp : finite P) (hq : finite Q) (hu : finite U) (hw : finite W)
    (hv : Measurable v) (hb : ∀ x, |v x| ≤ B) :
    cross μ ν (wt v P) Q ≤ A^2 * cross μ τ (wt v U) W := by
  rw [cross_move,cross_move μ τ]
  refine (h₁.pair (γ:=ν) ha hp hu (hq.weighted hv hb)).trans ?_
  rw [swap_weight,sq,mul_assoc]
  have h := h₂.pair (γ:=τ) ha hq hw (hu.weighted hv hb)
  rw [swap_weight μ τ τ v W U] at h
  exact mul_le_mul_of_nonneg_left h ha

theorem low_and_tail {a b : Medium} {L M : Probe}
    (hp : finite P) (hq : finite Q) (hl : finite L) (hm : finite M)
    (ha : 0 ≤ A) (hQ : rowBudget ν Q A) (hL : rowBudget ν L A)
    (he : hs (interior 1) ν (L-P) ≤ B) (hf : hs (interior 1) ν (M-Q) ≤ B) :
    cross (interior 1) ν (wt (delta a b) P) Q ≤
      cross (interior 1) ν (wt (delta a b) L) M + 2*(A*energyError a b)*B := by
  letI := observation_disk_finite 1
  have hx : 0 ≤ energyError a b := norm_nonneg _
  have hq' := hq.weighted (delta_meas a b) (delta_bound a b)
  have hl' := hl.weighted (delta_meas a b) (delta_bound a b)
  have h₁ := (cross_bound (μ:=interior 1) (ν:=ν) hq' (hl.diff hp)
    (hs_nn _ _ _) (op_of_hs hq')).trans
    (mul_le_mul (weighted_hs hq ha hQ a b) he (hs_nn _ _ _) (by positivity))
  have h₂ := (cross_bound (μ:=interior 1) (ν:=ν) hl' (hm.diff hq)
    (hs_nn _ _ _) (op_of_hs hl')).trans
    (mul_le_mul (weighted_hs hl ha hL a b) hf (hs_nn _ _ _) (by positivity))
  rw [cross_adjoint _ _ _ P Q]
  refine (cross_sub hq' hp hl).trans ?_
  rw [cross_adjoint _ _ _ Q L]
  refine (add_le_add ((cross_sub hl' hq hm).trans (add_le_add le_rfl h₂)) h₁).trans_eq ?_
  ring

#print axioms compare.both
#print axioms low_and_tail
end Helmholtz.Simple.Upper.Columns
end
