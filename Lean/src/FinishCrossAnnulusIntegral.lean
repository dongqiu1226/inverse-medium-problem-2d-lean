import FinishCrossAnnulusLocal
import Helmholtz.P1S4Smooth

/-!
§4.8 (C).  Differentiation in the two spatial variables only.
There is no smoothness hypothesis in the energy/time parameter.
Continuity of the first spatial derivative in this parameter follows
from interpolation, so differentiation under the integral can be
iterated without any assumption about joint high derivatives.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late.LongJets
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology
open Helmholtz.Interfaces (Pair)
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set ℝ} {B : ℝ} {f : ℝ → Pair → F}

private theorem lipschitz_bound {u : Pair → F} (hu : ContDiff ℝ ∞ u)
    (h : ∀ x, ‖iteratedFDeriv ℝ 1 u x‖ ≤ B) (x y : Pair) :
    ‖u x-u y‖ ≤ B*‖x-y‖ :=
  (convex_univ : Convex ℝ (univ : Set Pair)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hu.differentiable (by simp) z)
    (fun z _ => by simpa only [norm_iteratedFDeriv_one] using h z)
    (mem_univ y) (mem_univ x)

private theorem derivative_lipschitz {u : Pair → F} (hu : ContDiff ℝ ∞ u)
    (h : ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ B) (x y : Pair) :
    ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ B*‖x-y‖ :=
  lipschitz_bound (contDiff_infty_iff_fderiv.mp hu).2
    (fun z => norm_iteratedFDeriv_fderiv.trans_le (h z)) x y

private theorem joint (hB : 0 < B) (hc : ∀ x, ContinuousOn (fun t => f t x) K)
    (hf : ∀ t ∈ K, ContDiff ℝ ∞ (f t))
    (hb : ∀ t ∈ K, ∀ x, ‖iteratedFDeriv ℝ 1 (f t) x‖ ≤ B) (S : Set Pair) :
    ContinuousOn (Function.uncurry f) (K ×ˢ S) := by
  apply Metric.continuousOn_iff.mpr
  rintro ⟨s,x⟩ ⟨hs,_⟩ ε he
  obtain ⟨δ,hδ,hg⟩ := Metric.continuousOn_iff.mp (hc x) s hs (ε/2) (half_pos he)
  refine ⟨min δ (ε/2/B),by positivity,?_⟩
  rintro ⟨t,y⟩ ⟨ht,_⟩ h
  rw [Prod.dist_eq] at h
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  have hu := hg t ht ((le_max_left _ _).trans_lt h₁)
  have hv : dist y x < ε/2/B := (le_max_right _ _).trans_lt h₂
  have hw : dist (f t y) (f t x) < ε/2 := by
    rw [dist_eq_norm]
    apply (lipschitz_bound (hf t ht) (hb t ht) y x).trans_lt
    rw [mul_comm,← dist_eq_norm]
    exact (lt_div_iff₀ hB).mp hv
  exact (dist_triangle (f t y) (f t x) (f s x)).trans_lt
    ((add_lt_add hw hu).trans_eq (add_halves ε))

private theorem continuous_partial (hK : IsCompact K) (hB : 0 < B)
    (hc : ∀ x, ContinuousOn (fun t => f t x) K)
    (hf : ∀ t ∈ K, ContDiff ℝ ∞ (f t))
    (hb : ∀ t ∈ K, ∀ x, ‖iteratedFDeriv ℝ 1 (f t) x‖ ≤ B)
    (h₂ : ∀ t ∈ K, ∀ x, ‖iteratedFDeriv ℝ 2 (f t) x‖ ≤ B) (x : Pair) :
    ContinuousOn (fun t => fderiv ℝ (f t) x) K := by
  apply Metric.continuousOn_iff.mpr
  intro s hs ε he
  let r := ε/(8*B)
  have hr : 0 < r := by unfold r; positivity
  have hu := (hK.prod (isCompact_closedBall x r)).uniformContinuousOn_of_continuous
    (joint hB hc hf hb _)
  obtain ⟨δ,hδ,h₀⟩ := Metric.uniformContinuousOn_iff.mp hu (r*ε/8) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro t ht hd
  have dv := (hf t ht).differentiable (by simp)
  have dw := (hf s hs).differentiable (by simp)
  let g := f t - f s
  have dg (y : Pair) : fderiv ℝ g y = fderiv ℝ (f t) y - fderiv ℝ (f s) y :=
    ((dv y).hasFDerivAt.sub (dw y).hasFDerivAt).fderiv
  have hl (y z : Pair) : ‖fderiv ℝ g y - fderiv ℝ g z‖ ≤ (2*B)*‖y-z‖ := by
    rw [dg,dg,sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add
      (derivative_lipschitz (hf t ht) (h₂ t ht) y z)
      (derivative_lipschitz (hf s hs) (h₂ s hs) y z)).trans_eq (by ring))
  have ha (y : Pair) (hy : dist y x ≤ r) : ‖g y‖ ≤ r*ε/8 := by
    have hy' := mem_closedBall.mpr hy
    have hh := h₀ (t,y) (show (t,y) ∈ K ×ˢ closedBall x r from ⟨ht,hy'⟩)
      (s,y) (show (s,y) ∈ K ×ˢ closedBall x r from ⟨hs,hy'⟩)
      (by rw [Prod.dist_eq,dist_self]; exact max_lt hd hδ)
    change dist (f t y) (f s y) < _ at hh
    rw [dist_eq_norm] at hh
    exact hh.le
  rw [dist_eq_norm,← dg]
  refine (local_interpolation (dv.sub dw) (by positivity) (by positivity) hr hl x ha).trans_lt ?_
  have e₁ : 2*B*r = ε/4 := by unfold r; field_simp <;> ring
  have e₂ : 2*(r*ε/8)/r = ε/4 := by field_simp <;> ring
  linarith

def average (K : Set ℝ) (f : ℝ → Pair → F) (x : Pair) := ∫ t in K, f t x

theorem integral_bound (hK : IsCompact K) (hB : 0 < B)
    (hc : ∀ x, ContinuousOn (fun t => f t x) K)
    (hf : ∀ t ∈ K, ContDiff ℝ ∞ (f t)) (n : ℕ)
    (hb : ∀ i ≤ n+2, ∀ t ∈ K, ∀ x, ‖iteratedFDeriv ℝ i (f t) x‖ ≤ B) :
    ContDiff ℝ n (average K f) ∧
      ∀ x, ‖iteratedFDeriv ℝ n (average K f) x‖ ≤ B*volume.real K := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    refine ⟨?_,?_⟩
    · apply continuous_iff_continuousAt.mpr
      intro x
      have hd := continuous_partial hK hB hc hf (hb 1 (by omega)) (hb 2 (by omega)) x
      have he : HasFDerivAt (average K f) (average K (fun t => fderiv ℝ (f t)) x) x := by
        refine hasFDerivAt_integral_of_dominated_of_fderiv_le
          (F := fun y t => f t y) (F' := fun y t => fderiv ℝ (f t) y)
          (bound := fun _ => B) (univ_mem : univ ∈ 𝓝 x)
          (Eventually.of_forall fun y => ((hc y).integrableOn_compact hK).aestronglyMeasurable)
          ((hc x).integrableOn_compact hK) (hd.integrableOn_compact hK).aestronglyMeasurable
          ?_ (integrableOn_const hK.measure_lt_top.ne) ?_
        · filter_upwards [ae_restrict_mem hK.measurableSet] with t ht y _
          simpa only [norm_iteratedFDeriv_one] using hb 1 (by omega) t ht y
        filter_upwards [ae_restrict_mem hK.measurableSet] with t ht y _
        exact (((hf t ht).differentiable (by simp)) y).hasFDerivAt
      exact he.continuousAt
    intro x
    rw [norm_iteratedFDeriv_zero]
    apply norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
    intro t ht
    simpa only [norm_iteratedFDeriv_zero] using hb 0 (by omega) t ht x
  | succ n ih =>
    have hd := continuous_partial hK hB hc hf (hb 1 (by omega)) (hb 2 (by omega))
    have he (x : Pair) : HasFDerivAt (average K f) (average K (fun t => fderiv ℝ (f t)) x) x := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun y t => f t y) (F' := fun y t => fderiv ℝ (f t) y)
        (bound := fun _ => B) (univ_mem : univ ∈ 𝓝 x)
        (Eventually.of_forall fun y => ((hc y).integrableOn_compact hK).aestronglyMeasurable)
        ((hc x).integrableOn_compact hK) ((hd x).integrableOn_compact hK).aestronglyMeasurable
        ?_ (integrableOn_const hK.measure_lt_top.ne) ?_
      · filter_upwards [ae_restrict_mem hK.measurableSet] with t ht y _
        simpa only [norm_iteratedFDeriv_one] using hb 1 (by omega) t ht y
      filter_upwards [ae_restrict_mem hK.measurableSet] with t ht y _
      exact (((hf t ht).differentiable (by simp)) y).hasFDerivAt
    have eq : fderiv ℝ (average K f) = average K (fun t => fderiv ℝ (f t)) :=
      funext fun x => (he x).fderiv
    have ha := ih (f:=fun t => fderiv ℝ (f t)) hd
      (fun t ht => (contDiff_infty_iff_fderiv.mp (hf t ht)).2)
      (fun i hi t ht y => norm_iteratedFDeriv_fderiv.trans_le (hb (i+1) (by omega) t ht y))
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv,eq]
    refine ⟨⟨fun x => (he x).differentiableAt,by simp,ha.1⟩,?_⟩
    intro x
    rw [← norm_iteratedFDeriv_fderiv,eq]
    exact ha.2 x

#print axioms integral_bound
end Helmholtz.Nontrapping.ShellGain.Late.LongJets
end
