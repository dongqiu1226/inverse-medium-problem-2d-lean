import ScObservationResidual

/-!
Paper Lemma 4.7, lines 1102–1135. The tested estimate
for both H^{5/2} coefficients. The same angular field,
energy interval and spatial masks enter the measurement
and the original data norm.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap
open Helmholtz.Nontrapping.EscapeGraph


variable {a b L K h D A C Q S H : ℝ}
variable {r s w t : ResolvingRows} {v F : Signal} {e χ : ℝ → ℝ}
variable {m n l : Plane → ℝ} {κ : SpatialKernel} {p : ℕ → CircleL2}
variable {M N : Signal →L[ℂ] BandData a b}

theorem physical_input (hm : ∀ x, 0 < m x) (hn : ∀ x, 0 < n x)
    (hf : contrastInput m n F v) (hl : ∀ᵐ x : Plane, v x ≠ 0 → l x = 1)
    (hd : onDisk L v) (hN : measuresRows χ (inputRows h κ l m n s t) N)
    (hc : Continuous (bandProfile χ (inputRows h κ l m n s t)))
    (hb : ∀ z, ‖bandProfile χ (inputRows h κ l m n s t) z‖ ≤ H) :
    ∀ᵐ E ∂bandMeasure a b,
      N F E = (χ E:ℂ) • fieldData s t v (Real.sqrt E/h) := by
  apply input_identity hm hn hf hl (isCompact_closedBall (0:Plane) L) _ hN hc hb
  filter_upwards [hd] with x hx
  simpa [Metric.mem_closedBall] using hx

theorem data_integrable (ha : 0 < a) (hh : 0 < h)
    (hg : ContinuousOn (fieldData r w v) (Ioi 0)) (b : ℝ) :
    IntegrableOn (fun k ↦ dataError r w v k ^ 2) (Icc (a/h) (b/h)) := by
  have hu : Icc (a/h) (b/h) ⊆ Ioi 0 := fun _ hk ↦ (div_pos ha hh).trans_le hk.1
  have hp : Continuous (fun x : ℝ ↦ x^(3/2:ℝ)) :=
    continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num))
  exact ((hp.continuousOn.mul (hg.mono hu).norm).pow 2).integrableOn_compact isCompact_Icc

def hsCost (K a b D A C Q : ℝ) :=
  measuredCost K a b D (2*sobolevCost A b C Q)

/-- C. No replacement estimate is included in SobolevInput.
The output norm assumption on M is Lemma 4.6. -/
theorem lemma_4_7_sobolev
    (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) (hu : h ≤ 1)
    (hk : 0 ≤ K) (hd : 0 ≤ D) (hA : 0 ≤ A) (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (hp : circleBasis p) (hv : budget83 v S) (hL : onDisk L v)
    (hm : ∀ x, 0 < m x) (hn : ∀ x, 0 < n x)
    (hf : contrastInput m n F v) (hl : ∀ᵐ x : Plane, v x ≠ 0 → l x = 1)
    (hM : ‖M‖ ≤ 4*Real.pi*h*K)
    (hN : measuresRows χ (inputRows h κ l m n s t) N)
    (hc : Continuous (bandProfile χ (inputRows h κ l m n s t)))
    (hb : ∀ z, ‖bandProfile χ (inputRows h κ l m n s t) z‖ ≤ H)
    (hw : Continuous χ) (hχ : ∀ E ∈ Icc (a^2) (b^2), |χ E| ≤ D)
    (hg : ContinuousOn (fieldData r w v) (Ioi 0))
    (hrows : ∀ k ∈ Icc (a/h) (b/h),
      SobolevInput h k L A C Q (r k) (s k) ∧
      SobolevInput h k L A C Q (w k) (t k) ∧
      ColumnBound (diskRow L (r k)) (C*h^(1/2:ℝ)) ∧
      ColumnBound (diskRow L (t k)) (C*h^(1/2:ℝ))) :
    ‖gramOperator h M N F‖ ≤
      hsCost K a b D A C Q*h^(1/2:ℝ)*(waveBand (dataError r w v) a b h + S) := by
  have hpos := ha.trans_le hab
  have hcost : 0 ≤ 2*sobolevCost A b C Q := by unfold sobolevCost; positivity
  rw [project_gram]
  refine measured_residual ha hab hh hd hcost ((norm_nonneg _).trans hv.1)
    hk hM hw hχ hg (data_integrable ha hh hg b) (fun k _ ↦ le_abs_self _) ?_
  have hn' := physical_input hm hn hf hl hL hN hc hb
  have hE : ∀ᵐ E ∂bandMeasure a b, E ∈ Icc (a^2) (b^2) := ae_restrict_mem measurableSet_Icc
  filter_upwards [hn',hE] with E hx hE'
  have hr := wave_range ha hh hab hE'
  have hk' := (div_pos ha hh).trans_le hr.1
  have hb' : h*(Real.sqrt E/h) ≤ b := by rw [mul_comm]; exact (le_div_iff₀ hh).mp hr.2
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hrows _ hr
  rw [hx,← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (hχ E hE') (sobolev_both hp hh hu hk' hb' hA hC hQ h₁ h₂ h₃ h₄ hL hv)
    (norm_nonneg _) hd

#print axioms physical_input
#print axioms data_integrable
#print axioms lemma_4_7_sobolev

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
