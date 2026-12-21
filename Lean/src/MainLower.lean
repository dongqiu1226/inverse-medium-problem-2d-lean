import HourEAssembly
import HourDifference
import FinishB2Travel
import Helmholtz.MainSimple
import HourESharp
import HourBRows
import HourDSimple
import HourDVolume
import HourEData
import HourESmall
import FinishB4Prior
import WFB3Moduli
import HourBFan
import HourBCollar
import HourECharts
import NextB3Fixed

-- review/B8/optimal/B8Lower.lean

/-! The lower half of Theorem 1.2 requires no a priori upper stability.
The two norms may use different witnesses. Each witness is simultaneously
valid on every subset of the band. -/
noncomputable section
namespace Helmholtz.Simple
open Set Filter MeasureTheory Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.P1S5Flow.Perturb (two_perturbations)
open Helmholtz.Concentration.P1S5Geometry (ChordObservation optical_of_chord lemma_5_9_affine)
open Helmholtz.Concentration.BTwo.Ge.BVP
open Helmholtz.Interfaces.RayCompactness (boundaryMeasure)
open Helmholtz.Interfaces.RayForms (boundary_finite)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.Simple.Diff
set_option maxHeartbeats 1800000

variable {l : ℕ} {B β ε W d D : ℝ} {H : Radial.Profile} {F : Forward}

theorem three_terms_lower (c : ClassicalFacts H) (h : Acoustic.ForwardProblem (smallClass l β ε) F)
    (ho : PathOmega) (hi : SmoothInitialValue)
    (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (hB : 1 ≤ B) (hW : 0 < W) (hD : 0 < D) (hd : 0 < d)
    (hopt : ChordObservation B (smallClass l β ε) F W) :
    let m := (l:ℝ)+β
    let S := smallClass l β ε
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) →
      ∀ I : Set ℝ, I ⊆ Data.band K →
        (r * psi2 m K δ (effectiveRadius K δ) ≤ Data.omega S F energyError I δ ∧
         r * psiInf m K δ (effectiveRadius K δ) ≤ Data.omega S F uniformError I δ) ∧
        (Real.exp (-(D*K)) ≤ δ →
         r * psi2 m K δ K ≤ Data.omega S F energyError I δ ∧
         r * psiInf m K δ K ≤ Data.omega S F uniformError I δ) := by
  intro m S
  let : IsFiniteMeasure (boundaryMeasure B) := boundary_finite B
  have htail := physical_tail_small c h hm hb hv he
  have hpert := two_perturbations (D:=D) hm hb hv he hd
    (perturbationsE_of_chord c h hm hb hv he hB hW hopt)
  have hconc := lemma_5_9_affine (affine_from_analysis ho smooth_contraction hi) hB hm hb hv he
  have hopen := optical_of_chord (zero_lt_one.trans_le hB) hW.le hopt
  obtain ⟨c₀,hc,hs⟩ := all_samples hm hd hD htail supportCost_pos
    (fun u _ v _ => energy_le_uniform u v) hW hopen hconc hpert
  let a := c₀/3
  let L := D+3
  have ha : 0 < a := by unfold a; positivity
  have hL : 1 ≤ L := by unfold L; linarith
  have hL' := zero_lt_one.trans_le hL
  have hm' : 0 < m := by unfold m; positivity
  refine ⟨min a (a*L^(-m)),by positivity,?_⟩
  filter_upwards [hs,eventually_ge_atTop (2:ℝ)] with K hw hk
  intro δ hδ hδ' I hI
  have hk' : 0 < K := by linarith
  obtain ⟨h₂,h₀⟩ := hw δ hδ hδ'
  obtain ⟨u,hu,v,hv',t,b⟩ := lower_witness hc h₂
  obtain ⟨x,hx,y,hy,t',b'⟩ := lower_witness hc h₀
  have E : a*psi2 m K δ (effectiveRadius K δ) ≤ Data.omega S F energyError I δ :=
    (sandwich (S:=S) (P:=onSet F I δ) (J:=energyError)
      (fun _ hu _ hv _ => regular_energy_bound (small_regular hu) (small_regular hv))
      ⟨u,hu,v,hv',fun k z => t k (hI z),b⟩).1
  have U : a*psiInf m K δ (effectiveRadius K δ) ≤ Data.omega S F uniformError I δ :=
    (sandwich (S:=S) (P:=onSet F I δ) (J:=uniformError)
      (fun _ hu _ hv _ => regular_uniform_bound (small_regular hu) (small_regular hv))
      ⟨x,hx,y,hy,fun k z => t' k (hI z),b'⟩).1
  have hQ : 0 < effectiveRadius K δ := hk'.trans_le (Helmholtz2D.Radius.radius_ge hk' hδ)
  constructor
  · exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by unfold psi2; positivity)).trans E,
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by unfold psiInf; positivity)).trans U⟩
  intro hfloor

  have hR : effectiveRadius K δ ≤ L*K := Moduli.radius_ceiling hk hD hfloor
  have go (z : ℝ) (hz : 0 ≤ z) : min a (a*L^(-m)) * (z + K^(-m)) ≤
      a * (z + effectiveRadius K δ^(-m)) := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Moduli.compare_cost hm' hk' hL hQ hR hz) ha.le
  exact ⟨(go _ (by positivity)).trans E, (go _ (by positivity)).trans U⟩

#print axioms three_terms_lower
end Helmholtz.Simple
end

-- review/B8/optimal/B8United.lean

/- B8Joint.lean -/

/- B8Regularize.lean -/

/- pending/WFB3FinishTotal.lean -/
/-! main.tex, §5 first paragraph. A uniform L² estimate for the total
plane waves on the unit disk. The two families can have unrelated
cut resolvents and different representatives of their measured data. -/
noncomputable section
namespace Helmholtz.Simple.Diff.LowerAudit
open Set Filter MeasureTheory
open scoped Real Topology
open Helmholtz.Data Helmholtz.Acoustic Helmholtz.ScatteringPhysical
open Helmholtz.HourD (Geometry ClassicalFacts)
open Helmholtz.P1S5Flow.Perturb
open Helmholtz.Direct.Cut (Space Resolvent)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball onBall ball_ae mem_ball ball_norm volumeFactor)
open Helmholtz.Optimality.AngularParity.Disk.Wide (all_cuts CutAt unitDisk MaterialBound)
set_option maxHeartbeats 1700000

variable {S : Set Medium} {n : Medium} {F : Forward} {M C K k : ℝ}
  {H : Radial.Profile} {v : ℝ → Plane → ℂ} {R : Resolvent}

def OnUnitDisk (f : Plane → ℂ) (u : Space) :=
  ∀ᵐ x : Plane, ‖x‖ < 1 → u x = f x

def cost (K C M : ℝ) :=
  volumeFactor 1 + C*K*Real.sqrt (unitDisk.real univ*M^2)

theorem cost_nonneg (hK : 0 < K) (hc : 0 ≤ C) (M : ℝ) : 0 ≤ cost K C M :=
  add_nonneg (norm_nonneg _) (by positivity)

theorem represent_total (c : ClassicalFacts H) (hn : ContDiff ℝ 1 n.n)
    (hm : MaterialBound M n.n) (hc : 0 ≤ C) (hk : 0 < k) (hu : k ≤ K)
    (hR : CutAt H n k C R) (hv : ∀ θ, solution n k θ (v θ)) (d : ℝ) :
    ∃ u : Space, OnUnitDisk (field k v d) u ∧ ‖u‖ ≤ cost K C M := by
  let p := onBall 1 (incident k d) (incidentE_cont k d)
  let w := R ((k:ℂ)^2 • vectorE n k d)
  have hp : ‖p‖ ≤ volumeFactor 1 := by
    simpa only [one_mul] using ball_norm (r:=1) (incidentE_cont k d) zero_le_one
      (fun x _ => (incidentE_abs k d x).le)
  have hw := scatteredE_cut c hn hk hR.cut hv d
  have hq : ‖w‖ ≤ C*k*‖n.l2‖ := by
    refine (R.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hR.norm (norm_nonneg _)).trans_eq ?_)
    rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hk.le,vectorE_norm]
    field_simp
  refine ⟨p+w,?_,(norm_add_le _ _).trans (add_le_add hp (hq.trans ?_))⟩
  · filter_upwards [Lp.coeFn_add p w,ball_ae 1 (incident k d) (incidentE_cont k d),hw]
      with x hx hy hz
    intro h
    change p x = _ at hy
    change ‖x‖ ≤ 7 → w x = v d x at hz
    rw [hx,Pi.add_apply,hy,indicator_of_mem (mem_ball.mpr h),hz (by linarith)]
    rfl
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hu hc)
      (Real.le_sqrt_of_sq_le (contrastE_energy (n:=n) hm)) (norm_nonneg _)
      (mul_nonneg hc (hk.le.trans hu))

def TotalBound (S : Set Medium) (K L : ℝ) : Prop :=
  ∀ n ∈ S, ContDiff ℝ 1 n.n ∧ ∀ k ∈ Data.band K,
    ∀ v : ℝ → Plane → ℂ, (∀ θ, solution n k θ (v θ)) →
      ∀ d : ℝ, ∃ u : Space, OnUnitDisk (field k v d) u ∧ ‖u‖ ≤ L

theorem total_bound (c : ClassicalFacts H) (g : Geometry S) (hK : 2 ≤ K) :
    ∃ L, 0 ≤ L ∧ TotalBound S K L := by
  obtain ⟨M,C,_,hc,h⟩ := all_cuts c g
  refine ⟨cost K C M,cost_nonneg (by linarith) hc M,?_⟩
  intro n hn
  obtain ⟨hb,hd,hr⟩ := h n hn
  refine ⟨hd,?_⟩
  intro k hk v hv d
  have hk' : 1 ≤ k := by linarith [show K/2 ≤ k from hk.1]
  obtain ⟨R,hR⟩ := hr k hk'
  exact represent_total c hd hb hc (zero_lt_one.trans_le hk') hk.2 hR hv d
end Helmholtz.Simple.Diff.LowerAudit
end


/- pending/WFB3FinishBand.lean -/
/-! Compact-band convergence of the physical forward data, main.tex
1444. Start with the volume identity, moving the observation angle by
π. The two L² norms control the product even when the media differ.
The bound is uniform for a fixed K only. -/
noncomputable section
namespace Helmholtz.Simple.Diff.LowerAudit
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
    · have h : ‖p‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hb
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

end Helmholtz.Simple.Diff.LowerAudit
end

/- pending/WFB3FinishTravel.lean -/
/-! The optical upper bound for the sharpness witnesses survives
regularization of C⁴,¹ media. We first compare the two infima over
the same paths. This works even on the diagonal and requires no
measurable selection of minimizing rays. -/
noncomputable section
namespace Helmholtz.Simple.Diff.LowerAudit
open Set Filter MeasureTheory
open scoped Topology
open Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.Simple.OpticalVariation
open Helmholtz.Concentration.P1S5Geometry (arcDistance small_close linear_path
  linear_cost observedMeasure observedChords arc_integrable)
open Helmholtz.Concentration.Lines.Endpoint (circlePoint circlePoint_norm)
open Helmholtz.Interfaces.RayCompactness (boundaryMeasure)
open Helmholtz.Interfaces.RayForms (boundary_finite)
open Helmholtz.P1ChordArea (Pair)
open Helmholtz.Simple.Upper (delta_bound)
set_option maxHeartbeats 1800000

variable {l : ℕ} {β e B k : ℝ} {a b : Medium} {x y : Plane}

theorem optical_range (hl : 2 ≤ l) (he : e ≤ 1/2)
    (ha : a ∈ smallClass l β e) (x : Plane) :
    1/2 ≤ Real.sqrt (a.n x) ∧ Real.sqrt (a.n x) ≤ 2 := by
  have hx : |a.n x - 1| ≤ e := ((small_close ha hl).1.2 x).1
  have h := Real.sq_sqrt (a.pos x).le
  have hr := Real.sqrt_nonneg (a.n x)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  constructor <;> nlinarith

theorem speed_comparison (hl : 2 ≤ l) (he : e ≤ 1/2)
    (ha : a ∈ smallClass l β e) (hb : b ∈ smallClass l β e) (x : Plane) :
    Real.sqrt (a.n x) ≤ (1+2*uniformError a b)*Real.sqrt (b.n x) := by
  have hx := (optical_range hl he ha x).1
  have hy := (optical_range hl he hb x).1
  have hu : 0 ≤ uniformError a b := norm_nonneg _
  have h : a.n x-b.n x ≤ uniformError a b := (le_abs_self _).trans (delta_bound a b x)
  have hp : Real.sqrt (a.n x)-Real.sqrt (b.n x) ≤ uniformError a b := by
    rcases le_total (Real.sqrt (a.n x)) (Real.sqrt (b.n x)) with hi|hi
    · exact (sub_nonpos.mpr hi).trans hu
    have hh := mul_nonneg (sub_nonneg.mpr hi)
      (show 0 ≤ Real.sqrt (a.n x)+Real.sqrt (b.n x)-1 by linarith)
    nlinarith only [hh,h,Real.sq_sqrt (a.pos x).le,Real.sq_sqrt (b.pos x).le]
  nlinarith [mul_le_mul_of_nonneg_left hy hu]

theorem distance_comparison (hl : 2 ≤ l) (he : e ≤ 1/2)
    (ha : a ∈ smallClass l β e) (hb : b ∈ smallClass l β e)
    (hx : x ∈ disk B) (hy : y ∈ disk B) :
    distance B x y a.n - distance B x y b.n ≤ 4 * uniformError a b * ‖y-x‖ := by
  have hu : 0 ≤ uniformError a b := norm_nonneg _
  have hu' : 0 < 1+2*uniformError a b := by positivity
  have h₁ : distance B x y a.n / (1+2*uniformError a b) ≤ distance B x y b.n := by
    refine le_csInf ⟨_,_,linear_path hx hy,rfl⟩ ?_
    rintro _ ⟨γ,hγ,rfl⟩
    rw [div_le_iff₀ hu',mul_comm]
    refine (competitor hγ a.n).trans ?_
    unfold length
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one (length_integrable hγ a.cont.continuousOn)
      ((length_integrable hγ b.cont.continuousOn).const_mul _)
    intro t _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (speed_comparison hl he ha hb _) (norm_nonneg _)
  have h₂ := (competitor (linear_path hx hy) b.n).trans
    (linear_cost hx hy (by norm_num : (0:ℝ) ≤ 2) (fun z _ => (optical_range hl he hb z).2))
  nlinarith only [(div_le_iff₀ hu').mp h₁,mul_le_mul_of_nonneg_left h₂ hu]

theorem arc_limit {u : ℕ → Medium} (hl : 2 ≤ l) (he : e ≤ 1/2) (hB : 0 < B)
    (ha : a ∈ smallClass l β e) (hu : ∀ i, u i ∈ smallClass l β e)
    (h : Tendsto (fun i => (u i).linf) atTop (𝓝 a.linf)) (q : Pair) :
    Tendsto (fun i => arcDistance B (u i) q) atTop (𝓝 (arcDistance B a q)) := by
  have hx (s : ℝ) : circlePoint B s ∈ disk B :=
    mem_closedBall_zero_iff.mpr (circlePoint_norm hB _).le
  have ht : Tendsto (fun i => 4 * uniformError (u i) a *
      ‖circlePoint B q.2-circlePoint B q.1‖) atTop (𝓝 0) := by
    simpa only [uniformError,sub_self,norm_zero,mul_zero,zero_mul] using
      (((h.sub_const a.linf).norm.const_mul 4).mul_const ‖circlePoint B q.2-circlePoint B q.1‖)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun i => norm_nonneg _) ?_ ht
  intro i
  rw [Real.norm_eq_abs,abs_sub_le_iff]
  refine ⟨distance_comparison hl he (hu i) ha (hx _) (hx _),?_⟩
  have hw := distance_comparison hl he ha (hu i) (hx q.1) (hx q.2)
  rwa [show uniformError a (u i) = uniformError (u i) a from norm_sub_rev _ _] at hw

theorem clipped_limit {u v : ℕ → Medium} (hB : 0 < B) (hk : 0 ≤ k)
    (ha : ∀ q, Tendsto (fun i => arcDistance B (u i) q) atTop (𝓝 (arcDistance B a q)))
    (hb : ∀ q, Tendsto (fun i => arcDistance B (v i) q) atTop (𝓝 (arcDistance B b q))) :
    Tendsto (fun i => clippedEnergy (observedMeasure B) (arcDistance B) (u i) (v i) k) atTop
      (𝓝 (clippedEnergy (observedMeasure B) (arcDistance B) a b k)) := by
  let : IsFiniteMeasure (boundaryMeasure B) := boundary_finite B
  letI : IsFiniteMeasure (observedMeasure B) := by unfold observedMeasure; infer_instance
  unfold clippedEnergy
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · filter_upwards with i
    exact (arc_integrable hB (u i) (v i) hk).integrableOn.aestronglyMeasurable
  · filter_upwards with i
    filter_upwards with q
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (le_min zero_le_one (mul_nonneg hk (abs_nonneg _))) (min_le_left _ _)
  · exact integrable_const _
  filter_upwards with q
  exact (tendsto_const_nhds.min (((ha q).sub (hb q)).abs.const_mul k)).pow 2

#print axioms clipped_limit
end Helmholtz.Simple.Diff.LowerAudit
end


/- pending/WFB3FinishSize.lean -/
/-! The second jet enters the auxiliary optical estimate with its
actual norm, which can be much smaller than the common prior. -/
noncomputable section
namespace Helmholtz.Simple.Diff.LowerAudit
open Set Filter
open scoped Topology ContDiff
open Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.Concentration.P1S5Geometry (contrast_positive_order)
open Smoothing (Close)
variable {a b : Medium} {l j : ℕ} {β e r : ℝ} {u : ℕ → Medium}

def jetNorm (a : Medium) (j : ℕ) (x : Plane) :=
  ‖iteratedFDeriv ℝ j (fun y => a.n y - 1) x‖

theorem jet_le_sup (ha : a ∈ smallClass l β e) (hj : j ≤ l) (x : Plane) :
    jetNorm a j x ≤ uniformJet a.n j := by
  obtain ⟨_,_,M,_,_,_,hb,_⟩ := ha
  exact le_csSup ⟨M j,by rintro _ ⟨z,rfl⟩; exact hb j hj z⟩ (mem_range_self x)

theorem jet_change (ha : a ∈ smallClass l β e) (hb : b ∈ smallClass l β e)
    (hj : j ≤ l) (hj' : j ≤ 4) (h : Close 4 r a.n b.n) (x : Plane) :
    jetNorm a j x - jetNorm b j x ≤ r := by
  unfold jetNorm
  apply (norm_sub_norm_le _ _).trans
  by_cases hz : j = 0
  · subst j
    rw [iteratedFDeriv_zero_eq_comp,iteratedFDeriv_zero_eq_comp,Function.comp_apply,
      Function.comp_apply,← dist_eq_norm,LinearIsometryEquiv.dist_map,dist_eq_norm,
      sub_sub_sub_cancel_right]
    exact (h.point x).le
  rw [contrast_positive_order ha.2.1 hj hz,contrast_positive_order hb.2.1 hj hz]
  exact (h j hj' x).le

theorem sup_change (ha : a ∈ smallClass l β e) (hb : b ∈ smallClass l β e)
    (hj : j ≤ l) (hj' : j ≤ 4) (h : Close 4 r a.n b.n) :
    uniformJet a.n j - uniformJet b.n j ≤ r := by
  apply sub_le_iff_le_add.mpr
  apply csSup_le (range_nonempty _)
  rintro _ ⟨x,rfl⟩
  exact (sub_le_iff_le_add.mp (jet_change ha hb hj hj' h x)).trans
    (add_le_add le_rfl (jet_le_sup hb hj x))

theorem two_limit (hl : 2 ≤ l) (ha : a ∈ smallClass l β e)
    (hu : ∀ i, u i ∈ smallClass l β e)
    (h : ∀ r, 0 < r → ∀ᶠ i in atTop, Close 4 r (u i).n a.n) :
    Tendsto (fun i => twoSize (u i)) atTop (𝓝 (twoSize a)) := by
  have step (j : ℕ) (hj : j ≤ 2) :
      Tendsto (fun i => uniformJet (u i).n j) atTop (𝓝 (uniformJet a.n j)) := by
    apply Metric.tendsto_nhds.mpr
    intro r hr
    filter_upwards [h (r/2) (half_pos hr)] with i hi
    rw [Real.dist_eq,abs_sub_lt_iff]
    have hz := hj.trans hl
    have ht : j ≤ 4 := by omega
    exact ⟨(sup_change (hu i) ha hz ht hi).trans_lt (half_lt_self hr),
      (sup_change ha (hu i) hz ht hi.symm).trans_lt (half_lt_self hr)⟩
  simp only [twoSize,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  exact ((step 0 (by decide)).add (step 1 (by decide))).add (step 2 le_rfl)

#print axioms two_limit
end Helmholtz.Simple.Diff.LowerAudit
end


/- pending/WFB3FinishChord.lean -/
/-! Recover the chord comparison on the rough class from one common
optical construction for the approximating class. The radius is reduced
only for the lower witnesses and only after fixing the survey. -/
noncomputable section
namespace Helmholtz.Simple.Diff.LowerAudit
open Set Filter
open scoped Topology
open Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.P1S5Flow.Perturb (jacobiCostE jacobiCostE_large)
open Helmholtz.HourD (ClassicalFacts Geometry)
open Helmholtz.Simple.Upper
open Helmholtz.Concentration.P1S5Geometry (ChordObservation arcDistance observedMeasure small_mono)
open Smoothing (Approx)
set_option maxHeartbeats 2200000

variable {F G : Forward} {S U : Set Medium} {a : Medium} {u : ℕ → Medium}
  {l : ℕ} {B W k β e ε m : ℝ} {H : Radial.Profile}

theorem fixed_data (c : ClassicalFacts H) (s : Geometry S) (t : Geometry U)
    (f : Acoustic.ForwardProblem S F) (g : Acoustic.ForwardProblem U G)
    (ha : a ∈ S) (hu : ∀ i, u i ∈ U)
    (h : Tendsto (fun i => (u i).linf) atTop (𝓝 a.linf)) (hk : 1 ≤ k) :
    Tendsto (fun i => G (u i) k) atTop (𝓝 (F a k)) := by
  have hK : 2 ≤ 2*k := by linarith
  have hx : k ∈ Data.band (2*k) := ⟨by linarith,by linarith⟩
  obtain ⟨L,hL,hl⟩ := total_bound c t hK
  obtain ⟨D,hD,hd⟩ := total_bound c s hK
  have ht : Tendsto (fun i => bandCost (2*k) L D * uniformError (u i) a) atTop (𝓝 0) := by
    simpa only [uniformError,sub_self,norm_zero,mul_zero] using
      ((h.sub_const a.linf).norm.const_mul (bandCost (2*k) L D))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun i => compare_patterns c g f hK hl hd hL hD (hu i) ha hx) ht)

theorem chord_limit (c : ClassicalFacts H) (s : Geometry S) (t : Geometry U)
    (f : Acoustic.ForwardProblem S F) (g : Acoustic.ForwardProblem U G)
    (hs : smallClass l β e ⊆ S) (hl : 2 ≤ l) (he : e ≤ 1/2) (hB : 0 < B)
    (p : Approx (smallClass l β e) (U ∩ smallClass l β e))
    (h : ChordObservation B (U ∩ smallClass l β e) G W) :
    ChordObservation B (smallClass l β e) F W := by
  intro a ha b hb k hk
  obtain ⟨u,hu,_,hj,hd⟩ := p a ha
  obtain ⟨v,hv,_,hj',hd'⟩ := p b hb
  have hu' := fun i => (hu i).2
  have hv' := fun i => (hv i).2
  have ha' := fixed_data c s t f g (hs ha) (fun i => (hu i).1) hj hk
  have hb' := fixed_data c s t f g (hs hb) (fun i => (hv i).1) hj' hk
  have h₁ := arc_limit hl he hB ha hu' hj
  have h₂ := arc_limit hl he hB hb hv' hj'
  have hr := clipped_limit hB (zero_le_one.trans hk) h₁ h₂
  have ht := (two_limit hl ha hu' hd).max (two_limit hl hb hv' hd')
  exact le_of_tendsto_of_tendsto (ha'.sub hb').norm
    (((hr.sqrt.add ht).add_const k⁻¹).const_mul W)
    (Eventually.of_forall (fun i => h _ (hu i) _ (hv i) k hk))

theorem choose_chord (c : ClassicalFacts H) (s : Geometry (smallClass l β ε)) (t : Geometry U)
    (f : Acoustic.ForwardProblem (smallClass l β ε) F) (g : Acoustic.ForwardProblem U G)
    (hl : 2 ≤ l) (he : 0 < ε) {v : Survey} {o : Observation} {k₀ : ℝ} {r : Defect.Settings v}
    (hpatch : Approximation H v o U k₀ r)
    (p : ∀ e, 0 < e → e ≤ ε → Approx (smallClass l β e) (U ∩ smallClass l β e)) :
    ∃ e B W : ℝ, 0 < e ∧ e ≤ ε ∧ 1 ≤ B ∧ 0 < W ∧
      ChordObservation B (smallClass l β e) F W := by
  have hB := (v.hd.trans v.hb).le
  have hJ := zero_lt_one.trans_le (jacobiCostE_large hB)
  let e := min ε (min (1/2) ((1/8)/jacobiCostE v.b))
  have he' : 0 < e := by unfold e; positivity
  have hs : e ≤ ε := min_le_left _ _
  have hr : e ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hj : jacobiCostE v.b * e ≤ 1/8 := by
    rw [mul_comm]
    exact (le_div_iff₀ hJ).mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨W,hW,hw⟩ := chordE_subset (U:=U ∩ smallClass l β e) c g t hpatch
    inter_subset_left inter_subset_right hl hj
  exact ⟨e,v.b,W,he',hs,hB,hW,chord_limit c s t f g (fun _ h => small_mono h hs)
    hl hr (zero_lt_one.trans_le hB) (p e he' hs) hw⟩

#print axioms choose_chord
end Helmholtz.Simple.Diff.LowerAudit
end


/- B8Uniform.lean -/

/-! Theorem 1.2, lower estimates with the literal supremum norm.
The same constants apply to every physical representative. No appeal
to the simple-metric upper estimate or to a family of inverse estimates. -/
noncomputable section
namespace Helmholtz.Simple.Diff.LowerAudit
open Helmholtz.Data Helmholtz.P1S5Flow Helmholtz.Simple.Upper
open Helmholtz.HourD (ClassicalFacts Geometry forward_continuous)
open Helmholtz.Concentration.P1S5Geometry (small_mono)
open Helmholtz.Concentration.BTwo.Ge.BVP (PathOmega SmoothInitialValue)
open Set MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 2600000
variable {H : Radial.Profile} {U S T : Set Medium} {F G : Forward}
    {K δ M β ε d D : ℝ} {l : ℕ} {J : Medium → Medium → ℝ}

theorem subfamily (s : Geometry S) (hu : U ⊆ S) : Geometry U := by
  obtain ⟨a,B,Z,ha,hB,hr,hZ,hc⟩ := s
  refine ⟨a,B,Z,ha,hB,fun u h => hr u (hu h),hZ,?_⟩
  intro n hn
  apply hc n
  intro i
  obtain ⟨a,h,ha⟩ := hn i
  exact ⟨a,hu h,ha⟩

theorem dominate (c : ClassicalFacts H) (s : Geometry S)
    (f : Acoustic.ForwardProblem S F) (g : Acoustic.ForwardProblem S G)
    (hK : 2 ≤ K) (hd : 0 < δ)
    (ht : T ⊆ S) (hne : T.Nonempty) (hb : ∀ a ∈ S, ∀ b ∈ S, J a b ≤ M) :
    let L := Data.omega T F J (Data.band K) δ
    L ≤ modulus S J (onMean G K δ) ∧
    ∀ I : Set ℝ, I.Nonempty → I ⊆ Data.band K →
      L ≤ modulus S J (fun a b => maximum (mismatch G a b) I ≤ δ) := by
  intro L
  have hp : 0 < K := by linarith
  have h₁ : Data.band K ⊆ Ioi (0:ℝ) := fun k hk => by
    change 0 < k
    linarith [hk.1]
  have hF (a : Medium) (ha : a ∈ S) (k : ℝ) (hk : k ∈ Data.band K) : G a k = F a k := by
    have he : Tendsto (fun _ : ℕ => G a k) atTop (𝓝 (F a k)) :=
      fixed_data (u:=fun _ => a) c s s f g ha (fun _ => ha) tendsto_const_nhds
        (by linarith [hk.1])
    exact tendsto_nhds_unique tendsto_const_nhds he
  have hcont (a : Medium) (ha : a ∈ S) (b : Medium) (hb' : b ∈ S) :
      ContinuousOn (mismatch G a b) (Data.band K) := by
    obtain ⟨_,_,_,_,_,hr,_,_⟩ := s
    exact ((forward_continuous c g ha (hr _ ha).1).sub
      (forward_continuous c g hb' (hr _ hb').1)).norm.mono h₁
  have herr := error_sets hne (fun _ ha _ hb' => hb _ (ht ha) _ (ht hb'))
    (T:=onSet F (Data.band K) δ) (fun a _ => onSet_self _ _ hd.le a)
  have mono (P : Medium → Medium → Prop)
      (h : ∀ a ∈ S, ∀ b ∈ S, onSet G (Data.band K) δ a b → P a b) :
      L ≤ modulus S J P := by
    have hsup : BddAbove (errors S J P) := by
      refine ⟨M,?_⟩
      rintro _ ⟨a,ha,b,hb',_,rfl⟩
      exact hb a ha b hb'
    apply csSup_le herr.1
    rintro _ ⟨a,ha,b,hb',e,rfl⟩
    refine le_csSup hsup ⟨a,ht ha,b,ht hb',h a (ht ha) b (ht hb') ?_,rfl⟩
    intro k hk
    unfold mismatch
    rw [hF a (ht ha) k hk,hF b (ht hb') k hk]
    exact e k hk
  constructor
  · exact mono _ (fun a ha b hb' => mean_le hp
      ((hcont a ha b hb').integrableOn_compact isCompact_Icc))
  intro I hi hI
  rw [← omega_supremum hi hI hcont δ J]
  exact mono _ (fun _ _ _ _ e k hk => e k (hI hk))

def BandLower (S : Set Medium) (G : Forward) (J : Medium → Medium → ℝ)
    (K δ D L L' : ℝ) : Prop :=
  L ≤ modulus S J (onMean G K δ) ∧
  ∀ I : Set ℝ, I.Nonempty → I ⊆ Data.band K →
    let A := modulus S J (fun a b => maximum (mismatch G a b) I ≤ δ)
    L ≤ A ∧ (Real.exp (-(D*K)) ≤ δ → L' ≤ A)

theorem uniform_lower (c : ClassicalFacts H) (s : Geometry (smallClass l β ε))
    (f : Acoustic.ForwardProblem (smallClass l β ε) F)
    (ho : PathOmega) (hi : SmoothInitialValue)
    (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (hu : U ⊆ smallClass l β ε)
    (p : ∀ e, 0 < e → e ≤ ε → Smoothing.Approx (smallClass l β e) (U ∩ smallClass l β e))
    {v : Survey} {o : Observation} {k₀ : ℝ} {r : Defect.Settings v}
    (hpatch : Approximation H v o U k₀ r)
    (hD : 0 < D) (hd : 0 < d) :
    let m := (l:ℝ)+β
    let S := smallClass l β ε
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) →
      ∀ G : Forward, Acoustic.ForwardProblem S G →
      BandLower S G energyError K δ D (a*psi2 m K δ (effectiveRadius K δ)) (a*psi2 m K δ K) ∧
      BandLower S G uniformError K δ D (a*psiInf m K δ (effectiveRadius K δ)) (a*psiInf m K δ K) := by
  intro m S
  have hl : 2 ≤ l := by exact_mod_cast (by linarith : (2:ℝ) ≤ l)
  have g : Acoustic.ForwardProblem U F := fun a h => f a (hu h)
  obtain ⟨e,B,W,he',heε,hB,hW,hch⟩ := choose_chord c s (subfamily s hu) f g hl he hpatch p
  have ht : smallClass l β e ⊆ S := fun _ h => small_mono h heε
  have ft : Acoustic.ForwardProblem (smallClass l β e) F := fun a h => f a (ht h)
  obtain ⟨b,hb',_⟩ := smallClass_distinct hm hb hv he'
  obtain ⟨a,ha,h⟩ := three_terms_lower c ft ho hi hm hb hv he' hB hW hD hd hch
  refine ⟨a,ha,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℝ)] with K hK hK'
  intro δ hδ hδ' G hG
  obtain ⟨⟨h₂,h₀⟩,h'⟩ := hK δ hδ hδ' _ Subset.rfl
  obtain ⟨A,A'⟩ := dominate (J:=energyError) c s f hG hK' hδ ht ⟨b,hb'⟩
    (fun _ hx _ hy => regular_energy_bound (small_regular hx) (small_regular hy))
  obtain ⟨C,C'⟩ := dominate (J:=uniformError) c s f hG hK' hδ ht ⟨b,hb'⟩
    (fun _ hx _ hy => regular_uniform_bound (small_regular hx) (small_regular hy))
  exact ⟨⟨h₂.trans A, fun I hI hsub => ⟨h₂.trans (A' I hI hsub),
      fun hfloor => (h' hfloor).1.trans (A' I hI hsub)⟩⟩,
    ⟨h₀.trans C, fun I hI hsub => ⟨h₀.trans (C' I hI hsub),
      fun hfloor => (h' hfloor).2.trans (C' I hI hsub)⟩⟩⟩

#print axioms uniform_lower
end Helmholtz.Simple.Diff.LowerAudit
end

/- B8Beam.lean -/

/-! Lower witnesses only require the direct beam charts. No geodesic inverse,
stationary-phase atlas, lens regularity, or support recovery is used. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data (Medium Plane Forward)
open Helmholtz.HourD (ClassicalFacts BesselNormalization Geometry)
open Helmholtz.Radial (Profile)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Paper.WKB
open Helmholtz.Simple.PhaseLift (Pair)
open Defect MeasureTheory Set Filter Metric
open scoped Real
set_option maxHeartbeats 2300000

variable {H : Profile} {S : Set Medium} {F : Forward} {m k K : ℝ}
  {s : Survey} {o : Observation} {n : Medium} {a : Settings s} {d : Transport}

theorem BeamChart.lower_approximation (q : BeamChart H s o S a d K)
    (c : ClassicalFacts H) (h : TwoOrders H) (g : Geometry S) :
    ∃ (k₀ : ℝ) (a' : Settings s),
      Approximation H s (canonicalObservationE c h o) S k₀ a' := by
  obtain ⟨N,K',hN,hK',hcol⟩ := collar_uniform d h
  have hreg : ∀ n ∈ S, ContDiff ℝ 1 n.n := by
    obtain ⟨_,_,_,_,_,hS,_⟩ := g
    exact fun n hn ↦ (hS n hn).1
  refine ⟨max K K',q.settings N,?_⟩
  intro k hk
  have h₁ := le_of_max_le_left hk
  have h₂ := le_of_max_le_right hk
  have hk₁ := hK'.trans h₂
  have hk' := zero_lt_one.trans_le hk₁
  refine ⟨canonicalSourcesE c h s o hreg hk',commonE s d q.η H k,?_⟩
  intro n hn
  refine ⟨q.field n k,?_,q.interior_values c h g hn hk₁ h₁ N,?_⟩
  · intro t
    exact Gluing.defect (a:=q.settings N) c (hankel_away c.relations h) hk₁
      q.disk q.radius hN.le le_rfl (hcol k h₂) q.outer (q.transport n hn k h₁ t)
      (canonicalContinuousE c h s o (hreg n hn) hk' t) (q.tail n hn k h₁ t)
  intro v hv
  have hcircle := q.circle n hn
  exact trial_boundaryE (a:=a) (o:=canonicalObservationE c h o)
    (p:=q.p n) (η:=q.η) c hk' q.disk q.short hv.ge q.outer (q.transport n hn k h₁)
    (Incoming.common_strip (s.hd.trans s.hb) n (by change o.ρ ≤ s.b - 1; linarith [q.short,q.radius])) (joint_green c h g hn hk₁ s o).2 q.measurable
    ⟨hcircle.sign,hcircle.base,hcircle.correction,hcircle.rays⟩

theorem Incoming.FanAtlas.lower_approximation (q : Incoming.FanAtlas H s o S a d)
    (c : ClassicalFacts H) (h : TwoOrders H) (g : Geometry S) :
    ∃ (k₀ : ℝ) (a' : Settings s),
      Approximation H s (canonicalObservationE c h o) S k₀ a' := by
  obtain ⟨_,⟨b⟩⟩ := q.chart c.relations h
  exact b.lower_approximation c h g

#print axioms Incoming.FanAtlas.lower_approximation
end Helmholtz.Simple.Upper
end

/- B8Fan.lean -/

noncomputable section
namespace Helmholtz.Simple.Diff.LowerAudit
open Helmholtz.Data Helmholtz.P1S5Flow Helmholtz.Simple.Upper
open Helmholtz.HourD (ClassicalFacts Geometry)
open Helmholtz.Concentration.BTwo.Ge.BVP (PathOmega SmoothInitialValue)
open Helmholtz.Paper.WKB (TwoOrders)
open Set Filter
set_option maxHeartbeats 1800000
variable {H : Radial.Profile} {U : Set Medium} {F : Forward}
    {β ε d D : ℝ} {l : ℕ}

theorem lower_from_fan (c : ClassicalFacts H) (h : TwoOrders H)
    (s : Geometry (smallClass l β ε)) (f : Acoustic.ForwardProblem (smallClass l β ε) F)
    (ho : PathOmega) (hi : SmoothInitialValue)
    (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (hu : U ⊆ smallClass l β ε)
    (p : ∀ e, 0 < e → e ≤ ε → Smoothing.Approx (smallClass l β e) (U ∩ smallClass l β e))
    {v : Survey} {o : Observation} {a : Defect.Settings v} {d' : Defect.Transport}
    (q : Incoming.FanAtlas H v o U a d') (hD : 0 < D) (hd : 0 < d) :
    let m := (l:ℝ)+β
    let S := smallClass l β ε
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) →
      ∀ G : Forward, Acoustic.ForwardProblem S G →
      BandLower S G energyError K δ D (a*psi2 m K δ (effectiveRadius K δ)) (a*psi2 m K δ K) ∧
      BandLower S G uniformError K δ D (a*psiInf m K δ (effectiveRadius K δ)) (a*psiInf m K δ K) := by
  obtain ⟨_,_,hp⟩ := q.lower_approximation c h (subfamily s hu)
  exact uniform_lower c s f ho hi hm hb hv he hu p hp hD hd

#print axioms lower_from_fan
end Helmholtz.Simple.Diff.LowerAudit
end

/- B8Raw.lean -/

/-! A direct route from the same optical jet bounds as in §5 to the
physical lower witnesses. The chart construction only uses the
measurability and ray data of the cylinder. No stationary phase or
regularized travel-time theorem enters the lower estimates. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Data (Plane Medium Forward)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Interfaces.RayForms (BoundaryLaunchFamily)
open Helmholtz.P1S5Prior (Param media)
open Helmholtz.Radial (Profile Relations)
open Helmholtz.HourD (ClassicalFacts Geometry)
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.P1S5Flow (smallClass)
open Helmholtz.Concentration.BTwo.Ge.BVP (PathOmega SmoothInitialValue)
open Helmholtz.Simple.Diff.LowerAudit
open Helmholtz.Data (energyError uniformError)
open Adaptive Defect Defect.Cone
open MeasureTheory Filter Set Metric
open scoped Topology Real ContDiff
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 1024

variable {S : Set Medium} {hs : SimpleFamily S} {γ : ℝ} {H : Profile}
  {d : Collar hs γ} {F : Forward} {l : ℕ} {β ε D b : ℝ}

/-- The free input carries only unused bookkeeping constants. The atlas
sets the separation radius and amplitude threshold and subsequently the
same physical Green kernel is used throughout. -/
theorem JetBounds.direct_fan (h : JetBounds d) (hne : S.Nonempty)
    (p : RegularPolar hs (1+3*γ)) (hn : NormalVariationFormula)
    (hw : PolarJacobiFormula) (hl : SantaloIdentity)
    (hf : ∀ a, BoundaryLaunchFamily (1+γ) (media hs a))
    (facts : ClassicalFacts H) (h₂ : TwoOrders H) (hsy : Shell.HankelSymbol H) (hd : DiskFacts) :
    ∃ (s : Survey) (o : Observation) (a : Settings s) (d' : Transport),
      Nonempty (FanAtlas H s o S a d') := by
  obtain ⟨c,T,hc,⟨cy⟩,⟨w⟩⟩ := h.choose hne p hn hw hl hf
  let s := instrument γ c T d.pos hc
  have hj (n : Medium) (hn : n ∈ S) : Measurable (Function.uncurry (s.j n)) := by
    obtain ⟨_,q⟩ := cy.entry hn
    exact q.measurable
  have hb (n : Medium) (hn : n ∈ S) : Measurable (Function.uncurry (s.correct n)) :=
    (w.edges n hn).2.2.2.1
  obtain ⟨a,d',⟨q⟩⟩ := Cone.measured _ facts.relations hsy hd w.bound w.growth w.optics hj hb
  let o : Observation := ⟨5,1,1,1,1,1,1,1,1,1,1,1,one_pos,zero_le_one,zero_le_one,
    zero_le_one,one_pos,zero_le_one,zero_le_one,one_pos,chosenGreenE facts h₂⟩
  exact ⟨s,q.observation o,a,d',⟨q.atlas o⟩⟩

theorem JetBounds.uniform_lower (h : JetBounds d) (hne : S.Nonempty)
    (p : RegularPolar hs (1+3*γ)) (hn : NormalVariationFormula)
    (hw : PolarJacobiFormula) (hl : SantaloIdentity)
    (hf : ∀ a, BoundaryLaunchFamily (1+γ) (media hs a))
    (c : ClassicalFacts H) (h₂ : TwoOrders H) (hsy : Shell.HankelSymbol H) (hd : DiskFacts)
    (s : Geometry (smallClass l β ε)) (f : Acoustic.ForwardProblem (smallClass l β ε) F)
    (ho : PathOmega) (hi : SmoothInitialValue)
    (hm : 5 ≤ (l:ℝ)+β) (hβ : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (hu : S ⊆ smallClass l β ε)
    (approx : ∀ e, 0 < e → e ≤ ε → Diff.Smoothing.Approx (smallClass l β e) (S ∩ smallClass l β e))
    (hD : 0 < D) (hb : 0 < b) :
    let m := (l:ℝ)+β
    let U := smallClass l β ε
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-b) →
      ∀ G : Forward, Acoustic.ForwardProblem U G →
      BandLower U G energyError K δ D (a*psi2 m K δ (effectiveRadius K δ)) (a*psi2 m K δ K) ∧
      BandLower U G uniformError K δ D (a*psiInf m K δ (effectiveRadius K δ)) (a*psiInf m K δ K) := by
  obtain ⟨_,_,_,_,⟨q⟩⟩ := h.direct_fan hne p hn hw hl hf c h₂ hsy hd
  exact lower_from_fan c h₂ s f ho hi hm hβ hv he hu approx q hD hb

#print axioms JetBounds.direct_fan
#print axioms JetBounds.uniform_lower
end Helmholtz.Simple.Upper.Incoming.Boundary
end
