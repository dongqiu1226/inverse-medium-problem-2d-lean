import CnLocalFunctional

/-!
Lemma 3.1, lines 619–620. The distribution graph is closed in the
product of the two L² spaces. Consequently a complex derivative computed in
the ambient space is still in the graph. No H²-valued analyticity is assumed.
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

open Helmholtz.WaveWindow.FirstWave.PlanarTests (mult mult_ae mult_bound multField)


def localGraph (R : ℝ) : Submodule ℂ (Space × Space) where
  carrier := {p | ∀ φ, ∀ h : Here R φ, h.negative.action p.1 = h.test.action p.2}
  zero_mem' := by
    intro φ h
    simp
  add_mem' := by
    intro p q hp hq φ h
    change h.negative.action (p.1+q.1) = h.test.action (p.2+q.2)
    rw [map_add,map_add,hp φ h,hq φ h]
  smul_mem' := by
    intro a p hp φ h
    change h.negative.action (a • p.1) = h.test.action (a • p.2)
    rw [map_smul,map_smul,hp φ h]

theorem localGraph_iff {R : ℝ} {p : Space × Space} :
    p ∈ localGraph R ↔ InGraph R p.1 p.2 := graph_iff.symm

theorem localGraph_closed (R : ℝ) : IsClosed (localGraph R : Set (Space × Space)) := by
  have he : (localGraph R : Set (Space × Space)) =
      ⋂ φ : Field, ⋂ h : Here R φ,
        {p : Space × Space | h.negative.action p.1 = h.test.action p.2} := by
    ext p
    rw [mem_iInter]
    exact ⟨fun hh φ ↦ mem_iInter.mpr (hh φ),fun hh φ ↦ mem_iInter.mp (hh φ)⟩
  rw [he]
  exact isClosed_iInter fun φ ↦ isClosed_iInter fun h ↦ isClosed_eq
    (h.negative.action.continuous.comp continuous_fst)
    (h.test.action.continuous.comp continuous_snd)

theorem differentiable_in_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Submodule ℂ E} (hc : IsClosed (V : Set E))
    {F : ℂ → E} (hd : Differentiable ℂ F) (hv : ∀ z, F z ∈ V) :
    Differentiable ℂ (fun z ↦ (⟨F z,hv z⟩ : V)) := by
  intro z
  have ht := hasDerivAt_iff_tendsto_slope_zero.mp (hd z).hasDerivAt
  have he : deriv F z ∈ V := by
    apply hc.mem_of_tendsto ht
    filter_upwards with t
    exact V.smul_mem _ (V.sub_mem (hv _) (hv _))
  have hh : HasDerivAt (fun w ↦ (⟨F w,hv w⟩ : V)) (⟨deriv F z,he⟩ : V) z := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (Metric.tendsto_nhds.mp ht) ε hε
  exact hh.differentiableAt

def graphFirst (R : ℝ) : localGraph R →L[ℂ] Space :=
  (ContinuousLinearMap.fst ℂ Space Space).comp (localGraph R).subtypeL

def graphSecond (R : ℝ) : localGraph R →L[ℂ] Space :=
  (ContinuousLinearMap.snd ℂ Space Space).comp (localGraph R).subtypeL

theorem graph_relation (R : ℝ) (p : localGraph R) :
    InGraph R (graphFirst R p) (graphSecond R p) :=
  localGraph_iff.mp p.property

theorem graph_size (R : ℝ) (p : localGraph R) :
    ‖graphFirst R p‖ + ‖graphSecond R p‖ ≤ 2*‖p‖ := by
  change ‖p.val.1‖+‖p.val.2‖ ≤ 2*‖p.val‖
  rw [Prod.norm_def,two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

#print axioms localGraph_iff
#print axioms localGraph_closed
#print axioms differentiable_in_closed
#print axioms graph_relation
#print axioms graph_size

end Helmholtz.Direct.Comparison
end
