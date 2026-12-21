import GeStationaryModels

/-!
Lemma 5.7, lines 1884–1892. Classification C.
The bound for kρ ≥ 1 is expressed with the same radial function as
the Schur lemma. The factor k applies to both error terms.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

variable {ι : Type} [Fintype ι] {χ : Cuts ι} {Ω : ι → Set ℝ}
  {F : Optics} {q : PairX} {R c k A L C : ℝ}

def physicalKernel (F : Optics) (R L k : ℝ) (χ : Cuts ι) (σ τ : Bool) :=
  kernel (edgeMeasure L) (F.field R k σ) (F.field R k τ) χ k

def deviation (F : Optics) (R L k : ℝ) (χ : Cuts ι) (σ τ : Bool) (q : PairX) :=
  physicalKernel F R L k χ σ τ q - model F σ τ q

theorem scale_exact {r : ℝ} (hk : 0 < k) (hr : 1 ≤ k*r) :
    k*scaleLoss k r = Schur.err k r := by
  rw [Schur.err,if_pos hr,scaleLoss,mul_add,mul_inv_rev]
  congr 1
  · ring
  · rw [mul_left_comm,mul_inv_cancel₀ hk.ne',mul_one]

theorem far_bound (h : F.Regular R A) (hw : PeriodicOptics F R L)
    (hχ : ArcCover χ Ω L A) (hg : Geometry F R c) (hk : 1 ≤ k)
    (hf : FinitePhase F Ω R L k (ampCost A) C)
    (hq : Distinct R q) (hr : 1 ≤ k*gapRadius q) (σ τ : Bool) :
    |deviation F R L k χ σ τ q| ≤
      (Fintype.card ι:ℝ)*C*Schur.err k (gapRadius q) := by
  have hp := zero_lt_one.trans_le hk
  rw [deviation,physicalKernel,kernel,← model_sum hg hq hp hχ.1,← mul_sub,
    abs_mul,abs_of_pos hp,← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hp.le).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i _ ↦ arc_estimate h hw hχ hk hf hq hr σ τ i)) hp.le).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← scale_exact hp hr]
  ring

private theorem probe_integral_measurable {U P : Probe} {B : ℝ} {ν : Edge} [SFinite ν]
    (hu : BoundedProbe U B) (hp : BoundedProbe P B) {w : ℝ → ℝ}
    (hw : Measurable w) : Measurable (localIntegral ν U P w) := by
  have h₁ : Measurable (fun z : PairX × ℝ ↦ U z.1.1 z.2) :=
    hu.slice (measurable_fst.comp measurable_fst) measurable_snd
  have h₂ : Measurable (fun z : PairX × ℝ ↦ P z.1.2 z.2) :=
    hp.slice (measurable_snd.comp measurable_fst) measurable_snd
  have h₃ : Measurable (fun z : PairX × ℝ ↦ (w z.2 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hw.comp measurable_snd)
  have hm : Measurable (fun z : PairX × ℝ ↦ (w z.2 : ℂ) * link U P z.1 z.2) :=
    h₃.mul (h₁.mul (conj_meas h₂))
  exact hm.stronglyMeasurable.integral_prod_right' (ν := ν) |>.measurable

private theorem probe_kernel_measurable {U P : Probe} {B : ℝ} {ν : Edge} [SFinite ν]
    (hu : BoundedProbe U B) (hp : BoundedProbe P B) (hw : ArcSquare χ) :
    Measurable (kernel ν U P χ k) := by
  let f : ι → PairX → ℝ := fun i q ↦ ‖localIntegral ν U P (χ i) q‖^2
  have hf (i : ι) : Measurable (f i) :=
    (probe_integral_measurable (ν := ν) hu hp (hw.1 i)).norm.pow_const 2
  exact measurable_const.mul (Finset.measurable_sum (f := f) Finset.univ fun i _ ↦ hf i)

theorem kernel_measurable (h : F.Regular R A) (hk : 1 ≤ k)
    (hχ : ArcCover χ Ω L A) (σ τ : Bool) :
    Measurable (physicalKernel F R L k χ σ τ) := by
  let _ : IsFiniteMeasure (edgeMeasure L) :=
    ⟨by simp [edgeMeasure,Measure.restrict_apply]⟩
  exact probe_kernel_measurable (ν := edgeMeasure L) (k := k)
    (h.field_bound hk σ) (h.field_bound hk τ) hχ.1

theorem deviation_measurable (h : F.Regular R A) (hk : 1 ≤ k)
    (hχ : ArcCover χ Ω L A) (hg : Geometry F R c) (σ τ : Bool) :
    Measurable (deviation F R L k χ σ τ) :=
  (kernel_measurable h hk hχ σ τ).sub (model_measurable hg σ τ)

#print axioms scale_exact
#print axioms far_bound
#print axioms kernel_measurable
#print axioms deviation_measurable
end Helmholtz.Paper.Stationary
end
