import HourBTransport

/-! Support and measurability of the two terms produced by the
exterior cutoff. The commutator is an ordinary compactly supported
continuous function because the cutoff is constant near the pole. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect
open Helmholtz.Data (Medium Plane)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Paper.WKB
open MeasureTheory Filter Set Metric
open scoped Real Topology ContDiff
set_option maxHeartbeats 1300000

variable {v u : Wave} {χ : ScalarField} {x y : Plane} {k L : ℝ}

theorem local_laplacian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Plane → E} (h : LocalC v x) :
    ContinuousAt (fun z ↦ ∑ i : Fin 2,
      fderiv ℝ (fderiv ℝ v) z (basisVec i) (basisVec i)) x := by
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ v) x := h.here.fderiv_right (by norm_num)
  have h₂ : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ v)) x := h₁.fderiv_right (by norm_num)
  simp only [Fin.sum_univ_two]
  exact ((h₂.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const).add
    ((h₂.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const)

theorem core_measurable (hχ : ContDiff ℝ 2 χ) (hu : ∀ z, z ≠ y → LocalC u z)
    (n : Medium) (k : ℝ) : Measurable (coreTerm n k χ u y) := by
  apply measurable_of_continuousOn_compl_singleton y
  intro x hx
  have hx' : x ≠ y := hx
  have hv := hu x hx'
  have h₁ : ContinuousAt (complexLaplace u) x := local_laplacian hv
  have he : ContinuousAt (fun z ↦ (χ z:ℂ)*negativeHelmholtz n.n k u z) x := by
    have h₂ := hχ.continuous.continuousAt (x:=x)
    have h₃ := n.cont.continuousAt (x:=x)
    have h₄ := hv.here.continuousAt
    exact (Complex.continuous_ofReal.continuousAt.comp h₂).mul
      (h₁.neg.sub ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp h₃)).mul h₄))
  refine (he.congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with z hz
  simp [coreTerm,show z ≠ y from hz]

theorem negative_congr (n : ScalarField) (k : ℝ) (he : v =ᶠ[𝓝 x] u) :
    negativeHelmholtz n k v x = negativeHelmholtz n k u x := by
  have hf : fderiv ℝ v =ᶠ[𝓝 x] fderiv ℝ u := by
    filter_upwards [eventually_eventually_nhds.mpr he] with z hz
    exact (show v =ᶠ[𝓝 z] u from hz).fderiv_eq
  simp only [negativeHelmholtz,complexLaplace,lap,hf.fderiv_eq,he.eq_of_nhds]

structure ReceiverCut (χ : ScalarField) (L : ℝ) : Prop where
  smooth : ContDiff ℝ 2 χ
  inside : ∀ x, ‖x‖ < L → χ x = 1
  outside : ∀ x, 7 < ‖x‖ → χ x = 0
  bound : ∀ x, |χ x| ≤ 1

theorem ReceiverCut.localOne (h : ReceiverCut χ L) (hx : ‖x‖ < L) :
    χ =ᶠ[𝓝 x] fun _ ↦ 1 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with z hz
  exact h.inside z hz

theorem ReceiverCut.localZero (h : ReceiverCut χ L) (hx : 7 < ‖x‖) :
    χ =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz
  exact h.outside z hz

theorem ReceiverCut.outer_continuous (h : ReceiverCut χ L) (hy : ‖y‖ < L)
    (hv : ∀ z, z ≠ y → LocalC v z) : Continuous (outerTerm χ v) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = y
  · subst x
    refine (show ContinuousAt (fun _ : Plane ↦ (0:ℂ)) y from continuousAt_const).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
    exact outer_vanish (h.localOne hz) v
  have hx' := hv x hx
  have hχ : LocalC χ x := Eventually.of_forall (fun _ ↦ h.smooth.contDiffAt)
  have h₁ : ContinuousAt (laplace χ) x := local_laplacian hχ
  have h₂ := hχ.second.continuousAt
  have h₃ := hx'.second.continuousAt
  have h₄ := hx'.here.continuousAt
  have hd (i : Fin 2) : ContinuousAt (fun z => ((dirOne χ z i : ℝ) : ℂ) * dirOne v z i) x :=
    (Complex.continuous_ofReal.continuousAt.comp (h₂.clm_apply (continuousAt_const (y := basisVec i)))).mul
      (h₃.clm_apply (continuousAt_const (y := basisVec i)))
  unfold outerTerm crossDerivative
  simp only [Fin.sum_univ_two]
  exact (( (Complex.continuous_ofReal.continuousAt.comp h₁).mul h₄).add
    ((continuousAt_const (y := (2:ℂ))).mul ((hd 0).add (hd 1)))).neg

theorem ReceiverCut.outer_compact (h : ReceiverCut χ L) (v : Wave) :
    HasCompactSupport (outerTerm χ v) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:Plane) 7)
  intro z hz
  exact outer_vanish (h.localZero (by simpa [mem_closedBall] using hz)) v

theorem ReceiverCut.core_bound (h : ReceiverCut χ L) (n : Medium) (k : ℝ) {B : ℝ}
    (hb : 0 ≤ B) (hp : ∀ x, x ≠ y → χ x ≠ 0 → ‖negativeHelmholtz n.n k v x‖ ≤ B)
    (x : Plane) : ‖coreTerm n k χ v y x‖ ≤ B := by
  by_cases hx : x = y
  · simpa [coreTerm,hx] using hb
  by_cases hc : χ x = 0
  · simpa [coreTerm,hx,hc] using hb
  rw [coreTerm,if_neg hx,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.bound x)).trans (hp x hx hc)

#print axioms core_measurable
#print axioms ReceiverCut.outer_continuous
end Helmholtz.Simple.Upper.Defect
end
