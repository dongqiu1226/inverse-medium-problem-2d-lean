import HourBOperator
import HourBObservation

/-! main.tex 1962–1965. Estimate the weighted Hilbert–Schmidt kernel
using the L² norm of the actual contrast, not the area times its maximum. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Paper.Stationary Helmholtz.Paper.Stationary.Polar Helmholtz.Data
open MeasureTheory Filter Set Metric
open scoped Real ComplexConjugate
set_option maxHeartbeats 1100000

def delta (a b : Medium) : Scalar := fun x ↦ a.n x-b.n x

theorem delta_meas (a b : Medium) : Measurable (delta a b) :=
  (a.cont.sub b.cont).measurable

theorem delta_bound (a b : Medium) (x : Plane) : |delta a b x| ≤ uniformError a b := by
  let Z := uniformError a b
  have he : (fun y ↦ max |delta a b y| Z) =ᵐ[volume] fun _ ↦ Z := by
    filter_upwards [contrast_ae a b,contrast_uniform a b] with y hy hu
    rw [hy] at hu
    exact max_eq_right hu
  have hc : Continuous (fun y ↦ max |delta a b y| Z) :=
    (a.cont.sub b.cont).abs.max continuous_const
  exact (le_max_left _ _).trans_eq (congrFun ((Continuous.ae_eq_iff_eq
    (volume : Measure Plane) hc continuous_const).mp he) x)

theorem delta_energy (a b : Medium) :
    Integrable (fun x ↦ |delta a b x|^2) ∧
    (∫ x, |delta a b x|^2) = energyError a b^2 := by
  let v := contrast a b
  have he : (fun x ↦ ‖v x‖^2) =ᵐ[volume] (fun x ↦ |delta a b x|^2) := by
    filter_upwards [contrast_ae a b] with x hx
    change ‖contrast a b x‖^2 = _
    rw [hx,Real.norm_eq_abs] <;> rfl
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  refine ⟨hi.congr he,?_⟩
  rw [← integral_congr_ae he]
  change _ = ‖v‖^2
  symm
  simpa only [real_inner_self_eq_norm_sq] using MeasureTheory.L2.inner_def (𝕜:=ℝ) v v

namespace Columns

def rowBudget (ν : Edge) (P : Probe) (A : ℝ) :=
  ∀ x : Plane, (∫ t, ‖P x t‖^2 ∂ν) ≤ A^2

theorem hs_flip {μ : Space} {ν : Edge} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {P : Probe} (hp : finite P) :
    hs μ ν P^2 = ∫ x, (∫ t, ‖P x t‖^2 ∂ν) ∂μ ∧
    Integrable (fun x ↦ ∫ t, ‖P x t‖^2 ∂ν) μ := by
  obtain ⟨A,hA⟩ := hp
  have hi : MemLp (Function.uncurry P) 2 (μ.prod ν) :=
    bounded_L2 hA.1 (fun q ↦ hA.2 _ _)
  have hj := (memLp_two_iff_integrable_sq_norm hA.1.aestronglyMeasurable).mp hi
  refine ⟨?_,hj.integral_prod_left⟩
  rw [hs_sq]
  exact (integral_prod_symm _ hj).symm.trans (integral_prod _ hj)

theorem weighted_hs {D A : ℝ} {ν : Edge} [IsFiniteMeasure ν] {P : Probe}
    (hp : finite P) (ha : 0 ≤ A) (hr : rowBudget ν P A) (a b : Medium) :
    hs (interior D) ν (wt (delta a b) P) ≤ A*energyError a b := by
  letI := observation_disk_finite D
  have hx : 0 ≤ energyError a b := norm_nonneg _
  have hw := hp.weighted (delta_meas a b) (delta_bound a b)
  obtain ⟨hi,he⟩ := delta_energy a b
  obtain ⟨heq,hj⟩ := hs_flip (μ:=interior D) (ν:=ν) hw
  apply le_of_sq_le_sq _ (by positivity)
  rw [heq,mul_pow,← he]
  have hh := setIntegral_le_integral (s:=ball (0:Plane) D) hi
    (Eventually.of_forall (fun _ ↦ sq_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (sq_nonneg A))
  rw [← integral_const_mul]
  apply integral_mono hj (hi.restrict.const_mul _)
  intro x
  simp only [wt,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,integral_const_mul]
  rw [mul_comm (A^2)]
  exact mul_le_mul_of_nonneg_left (hr x) (sq_nonneg _)

theorem cross_physical (D L : ℝ) (P : Probe) (a b : Medium) :
    cross (interior D) (PhaseLift.edgeMeasure L) (wt (delta a b) P) P =
      Real.sqrt (mass (interior D) (PhaseLift.edgeMeasure L) P (contrast a b)) := by
  have he : bilinear (interior D) (wt (delta a b) P) P =
      response (interior D) P (contrast a b) := by
    funext q
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (contrast_ae a b)] with x hx
    simp only [wt,columnProduct,delta,hx,map_mul,Complex.conj_ofReal]
    ring
  rw [cross,he] <;> rfl

end Columns

open scoped Classical in
def bulk (s : Survey) (o : Observation) (a : Medium) (k : ℝ) : Probe :=
  fun x t ↦ if x ∈ ball (0:Plane) 1 then
    (Real.sqrt k:ℂ)*o.green a k x (PhaseLift.Single.boundaryPoint s.b t) else 0

def corrected (s : Survey) (a : Medium) (k : ℝ) : Probe :=
  (s.model a).field s.D k false

def perimeter (s : Survey) := PhaseLift.edgeMeasure (arclength s.b)

theorem unit_support (s : Survey) (P : Probe) (a b : Medium) :
    Columns.cross (interior s.D) (perimeter s) (Columns.wt (delta a b) P) P =
      Columns.cross (interior 1) (perimeter s) (Columns.wt (delta a b) P) P := by
  have he : Columns.bilinear (interior s.D) (Columns.wt (delta a b) P) P =
      Columns.bilinear (interior 1) (Columns.wt (delta a b) P) P := by
    funext p
    unfold Columns.bilinear Helmholtz.Paper.Stationary.interior
    rw [← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ ball (0:Plane) 1
    · rw [indicator_of_mem (ball_subset_ball s.hd.le hx),indicator_of_mem hx]
    have hx' : 1 ≤ ‖x‖ := by simpa [mem_ball] using hx
    rw [indicator_of_notMem hx]
    by_cases ht : x ∈ ball (0:Plane) s.D
    · rw [indicator_of_mem ht]
      simp [Columns.wt,delta,a.exterior x hx',b.exterior x hx']
    exact indicator_of_notMem ht _
  unfold Columns.cross
  rw [he]

theorem signal_exact (s : Survey) (a b : Medium) (k : ℝ) :
    s.signal a b k = Real.sqrt k *
      Columns.cross (interior 1) (perimeter s)
        (Columns.wt (delta a b) (corrected s a k)) (corrected s a k) := by
  rw [← unit_support,perimeter,Columns.cross_physical] <;> rfl

#print axioms Columns.weighted_hs
#print axioms signal_exact
end Helmholtz.Simple.Upper
end
