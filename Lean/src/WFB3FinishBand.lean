import WFB3FinishTotal
import HourDVolume
import HourEData

/-! Compact-band convergence of the physical forward data, main.tex
1444. Start with the volume identity, moving the observation angle by
π. The two L² norms control the product even when the media differ.
The bound is uniform for a fixed K only. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Regularization
open Set MeasureTheory Filter
open scoped Real Topology
open Helmholtz.Data Helmholtz.Acoustic Helmholtz.ScatteringPhysical
open Helmholtz.Nontrapping (mediumDifference)
open Helmholtz.HourD (ClassicalFacts Geometry physical_difference forward_continuous)
open Helmholtz.Direct.Cut (Space)
open Helmholtz.Direct.Comparison (plane_product)
open Helmholtz.P1S5Flow.Perturb (patternE_norm)
open Helmholtz.Simple.Upper (delta_bound)
set_option maxHeartbeats 2000000

variable {S U : Set Medium} {F G : Forward} {a b : Medium}
  {H : Radial.Profile} {K k L D : ℝ} {v w : ℝ → Plane → ℂ}

theorem product_bound {x y : Space} {z : ℝ × ℝ}
    (hx : OnUnitDisk (field k v (z.1+π)) x)
    (hy : OnUnitDisk (field k w z.2) y) :
    ‖productKernel k v w (mediumDifference a b) z‖ ≤ uniformError a b * (‖x‖ * ‖y‖) := by
  have he : 0 ≤ uniformError a b := norm_nonneg _
  obtain ⟨hi,hp⟩ := plane_product x y
  unfold productKernel
  rw [← integral_indicator measurableSet_ball]
  refine (norm_integral_le_of_norm_le (hi.const_mul (uniformError a b)) ?_).trans ?_
  · filter_upwards [hx,hy] with p hx' hy'
    by_cases hb : p ∈ Metric.ball (0 : Plane) 1
    · have h : ‖p‖ < 1 := mem_ball_zero_iff.mp hb
      rw [indicator_of_mem hb,Helmholtz.ScatteringPhysical.integrand,norm_mul,norm_mul,hx' h,hy' h,mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      change ‖((a.n p - b.n p : ℝ) : ℂ)‖ ≤ uniformError a b
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact delta_bound a b p
    rw [indicator_of_notMem hb,norm_zero]
    exact mul_nonneg he (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hp he

def bandCost (K L D : ℝ) := Real.sqrt (arcPair.real univ) * Real.sqrt (K^3/(8*π)) * (L*D)

theorem compare_patterns (c : ClassicalFacts H) (f : ForwardProblem S F)
    (g : ForwardProblem U G) (hK : 2 ≤ K) (hl : TotalBound S K L)
    (hd : TotalBound U K D) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (ha : a ∈ S) (hb : b ∈ U) (hk : k ∈ Data.band K) :
    ‖F a k - G b k‖ ≤ bandCost K L D * uniformError a b := by
  have hk' : 0 < k := by linarith [show K/2 ≤ k from hk.1]
  obtain ⟨v,hv,hP⟩ := f a ha k hk'
  obtain ⟨w,hw,hQ⟩ := g b hb k hk'
  have hf := physical_difference c (hl a ha).1 (hd b hb).1 hk' hv hw hP hQ
  obtain ⟨P,hp,ep⟩ := hP
  obtain ⟨Q,hq,eq⟩ := hQ
  have he : 0 ≤ uniformError a b := norm_nonneg _
  have hc : ‖coeff k‖ ≤ Real.sqrt (K^3/(8*π)) := by
    apply Real.le_sqrt_of_sq_le
    rw [coeff_sq hk'.le]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hk'.le hk.2 3) (by positivity)
  refine (patternE_norm (P:=F a k-G b k)
    (M:=Real.sqrt (K^3/(8*π)) * (uniformError a b * (L*D))) (by positivity) ?_).trans_eq
      (by unfold bandCost; ring)
  filter_upwards [ep,eq,Lp.coeFn_sub (F a k) (G b k)] with z hz ht hs
  have hi : P z - Q z = coeff k * productKernel k v w (mediumDifference a b) z :=
    congrFun (coefficient_unique (subtract_expansions (hp z.2) (hq z.2)) (hf z.2)) z.1
  obtain ⟨x,hx,hx'⟩ := (hl a ha).2 k hk v hv (z.1+π)
  obtain ⟨y,hy,hy'⟩ := (hd b hb).2 k hk w hw z.2
  rw [hs,Pi.sub_apply,← hz,← ht,hi,norm_mul]
  exact mul_le_mul hc ((product_bound (a:=a) (b:=b) (z:=z) hx hy).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hx' hy' (norm_nonneg _) hL) he)) (norm_nonneg _) (Real.sqrt_nonneg _)

def Dense (S U : Set Medium) : Prop :=
  ∀ a ∈ S, ∃ u : ℕ → Medium, (∀ i, u i ∈ U) ∧
    Tendsto (fun i => (u i).l2) atTop (𝓝 a.l2) ∧
    Tendsto (fun i => (u i).linf) atTop (𝓝 a.linf)

theorem data_limit (c : ClassicalFacts H) (f : ForwardProblem S F)
    (g : ForwardProblem U G) (s : Geometry S) (t : Geometry U) (h : Dense S U) :
    UniformApproximation S U F G := by
  intro K hK a ha
  obtain ⟨L,hL,hl⟩ := total_bound c t hK
  obtain ⟨D,hD,hd⟩ := total_bound c s hK
  obtain ⟨u,hu,h₂,h₀⟩ := h a ha
  have hk : Data.band K ⊆ Ioi 0 := by
    intro k hb
    change 0 < k
    linarith [show K/2 ≤ k from hb.1]
  refine ⟨u,fun i => bandCost K L D * uniformError (u i) a,hu,h₂,h₀,
    (forward_continuous c f ha (hd a ha).1).mono hk,
    fun i => (forward_continuous c g (hu i) (hl _ (hu i)).1).mono hk,?_,?_⟩
  · simpa only [uniformError,sub_self,norm_zero,mul_zero] using
      ((h₀.sub_const a.linf).norm.const_mul (bandCost K L D))
  intro i k hb
  exact compare_patterns c g f hK hl hd hL hD (hu i) ha hb

#print axioms data_limit
end Helmholtz.Simple.Diff.Regularization
end
