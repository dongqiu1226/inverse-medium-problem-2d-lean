import CnMeasuredBand
import CnContinuousBand
import CnEntireGraph

/-!
Lines 160–165, 564–566 and 706–708. Work with the unnormalized product
of the two arclength measures and restrict Lebesgue measure to the entire
frequency band. A positive-frequency continuity theorem for a single direct
problem is isolated separately. There is no uniform bound on this input.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent


open Helmholtz.Direct.Interpolation

def PhysicalMap (A : Set Medium) (F : Forward) :=
  ∀ n ∈ A, ∀ k : ℝ, 0 < k → ∃ U : TotalField, Physical F n k U

def AxisContinuity : Prop :=
  ∀ n : Medium, OriginalMedium n → ∀ W : ℝ → MatrixField,
    (∀ k : ℝ, 0 < k → ∀ α : ℝ, ∃ v : Field, OutgoingSolution n k α v ∧
      Pattern k (v-inc k α) (fun θ ↦ W k θ α)) →
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ W p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ (univ : Set (ℝ × ℝ)))

def deltaE (F : Forward) (n m : Medium) (α K : ℝ) := mean (error F n m) α K

variable {A : Set Medium} {F : Forward} {n m : Medium} {a b α K : ℝ}

theorem PhysicalMap.continuous (h : PhysicalMap A F) (hc : AxisContinuity)
    (hn : n ∈ A) (hm : OriginalMedium n) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F n p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ (univ : Set (ℝ × ℝ))) := by
  apply hc n hm (F n)
  intro k hk α
  obtain ⟨U,hU⟩ := h n hn k hk
  exact ⟨fun x ↦ U x α,hU α⟩

theorem error_integrable (h : PhysicalMap A F) (hc : AxisContinuity)
    (hA : ∀ n ∈ A, OriginalMedium n) (hn : n ∈ A) (hm : m ∈ A) (ha : 0 < a) (b : ℝ) :
    IntegrableOn (error F n m) (Icc a b) := by
  letI := finite_arc
  let f := fun p : ℝ × ℝ × ℝ ↦ ‖F n p.1 p.2.1 p.2.2 - F m p.1 p.2.1 p.2.2‖^2
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let S := Icc a b ×ˢ (Icc 0 (2*π) ×ˢ Icc 0 (2*π))
  have hf : ContinuousOn f S := by
    apply (((h.continuous hc hn (hA _ hn)).sub
      (h.continuous hc hm (hA _ hm))).norm.pow 2).mono
    exact fun p hp ↦ ⟨ha.trans_le hp.1.1,mem_univ _⟩
  have hs : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hi : Integrable f (μ.prod (ν.prod ν)) := by
    unfold μ ν
    rw [Measure.prod_restrict,Measure.prod_restrict]
    exact (hf.integrableOn_compact hs).mono_set
      (Set.prod_mono Subset.rfl (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
  let q := fun k : ℝ ↦ ∫ z, f (k,z) ∂ν.prod ν
  have hq : Integrable q μ := by
    have hj := ((integrable_prod_iff hi.aestronglyMeasurable).mp hi).2
    have he (p) : ‖f p‖ = f p := Real.norm_of_nonneg (sq_nonneg _)
    simp_rw [he] at hj
    exact hj
  have h₀ : Integrable (fun _ ↦ (1:ℝ)) μ :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  change Integrable (fun k ↦ Real.sqrt (q k)) μ
  apply (h₀.add hq).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable
    hq.aestronglyMeasurable)
  filter_upwards with k
  have hp : 0 ≤ q k := integral_nonneg (fun _ ↦ sq_nonneg _)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  simp only [Pi.add_apply]
  nlinarith [Real.sq_sqrt hp,sq_nonneg (Real.sqrt (q k)-1)]

theorem deltaE_nn (F : Forward) (n m : Medium) (hα : α < 1) (hK : 0 < K) :
    0 ≤ deltaE F n m α K := mean_nonneg hα hK (error_nn F n m)

theorem half_mean (F : Forward) (n m : Medium) (K : ℝ) :
    deltaE F n m (1/2) K = 2/K * ∫ k in Icc (K/2) K, error F n m k := by
  rw [deltaE,mean,show (1:ℝ)/2*K = K/2 by ring,show K-K/2 = K/2 by ring]
  rw [div_div_eq_mul_div,div_mul_eq_mul_div,mul_comm]

#print axioms PhysicalMap.continuous
#print axioms error_integrable
#print axioms deltaE_nn
#print axioms half_mean

end Helmholtz.Direct.Comparison
end
