import CnCut
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
For a canonical cut the output has a continuous representative on the
whole closed disk. Uniqueness on the open disk and the closed graph
theorem give a uniform sup bound on all those representatives.
-/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology
open Helmholtz.Direct.Cut
namespace Helmholtz.WFA2

private abbrev K (S : ℝ) := closedBall (0 : Plane) S
private abbrev U (S : ℝ) := ball (0 : Plane) S

variable {S : ℝ}

private theorem rep_ext (hS : 0 < S) {v w : C(↥(K S), ℂ)}
    (h : ∀ᵐ x : Plane, ∀ hx : x ∈ U S,
      v ⟨x, ball_subset_closedBall hx⟩ = w ⟨x, ball_subset_closedBall hx⟩) : v = w := by
  classical
  let e := fun (z : C(↥(K S), ℂ)) (x : Plane) ↦ if hx : x ∈ K S then z ⟨x,hx⟩ else 0
  have hc (z) : ContinuousOn (e z) (K S) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (K S).domRestrict (e z) = z := by
      funext x
      simp only [Set.domRestrict, e, dif_pos x.property]
    rw [he]
    exact z.continuous
  have ha : e v =ᵐ[volume.restrict (U S)] e w := by
    apply (ae_restrict_iff' (show MeasurableSet (U S) from isOpen_ball.measurableSet)).mpr
    filter_upwards [h] with x hx h'
    simpa only [e, dif_pos (ball_subset_closedBall h')] using hx h'
  have he := Measure.eqOn_open_of_ae_eq ha isOpen_ball ((hc v).mono ball_subset_closedBall)
    ((hc w).mono ball_subset_closedBall)
  have ht : K S ⊆ closure (U S) := (closure_ball _ hS.ne').symm.subset
  have he' := he.of_subset_closure (hc v) (hc w) ball_subset_closedBall ht
  ext x
  simpa only [e, dif_pos x.property] using he' x.property

theorem bounded_representatives {G : Resolvent} (hS : 0 < S)
    (hG : ∀ f, ∃ u : Plane → ℂ, Continuous u ∧
      ∀ᵐ x : Plane, G f x = (U S).indicator u x) :
    ∃ V : Space →L[ℂ] C(↥(K S), ℂ), ∀ f,
      ∀ᵐ x : Plane, ∀ hx : x ∈ U S,
        G f x = V f ⟨x, ball_subset_closedBall hx⟩ := by
  choose u hu he using hG
  let v : Space → C(↥(K S), ℂ) := fun f ↦
    ⟨fun x ↦ u f x, (hu f).comp continuous_subtype_val⟩
  have hv (f) : ∀ᵐ x : Plane, ∀ hx : x ∈ U S,
      G f x = v f ⟨x, ball_subset_closedBall hx⟩ := by
    filter_upwards [he f] with x hx hx'
    rw [hx, indicator_of_mem hx']
    rfl
  let V : Space →ₗ[ℂ] C(↥(K S), ℂ) :=
    { toFun := v
      map_add' := by
        intro f g
        apply rep_ext hS
        filter_upwards [hv f, hv g, hv (f+g), Lp.coeFn_add (G f) (G g)] with x hf hg h hx h'
        rw [← h h', map_add, hx, Pi.add_apply, hf h', hg h']
        rfl
      map_smul' := by
        intro c f
        apply rep_ext hS
        filter_upwards [hv f, hv (c • f), Lp.coeFn_smul c (G f)] with x hf h hx h'
        rw [← h h', map_smul, hx, Pi.smul_apply, hf h']
        rfl }
  have hV : Continuous V := by
    apply V.continuous_of_seq_closed_graph
    intro a f y ha hy
    obtain ⟨φ,hφ,ht⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((G.continuous.tendsto f).comp ha)).exists_seq_tendsto_ae
    apply rep_ext hS
    filter_upwards [ht, ae_all_iff.mpr (fun n ↦ hv (a (φ n))), hv f] with x hx hn hf h'
    have hy' := ((ContinuousMap.evalCLM ℂ (M := ℂ) (⟨x, ball_subset_closedBall h'⟩ : K S)).continuous.tendsto y).comp
      (hy.comp hφ.tendsto_atTop)
    refine tendsto_nhds_unique hy' ?_
    rw [← show G f x = V f ⟨x, ball_subset_closedBall h'⟩ from hf h']
    exact hx.congr' (Eventually.of_forall (fun n ↦ hn n h'))
  exact ⟨⟨V,hV⟩,hv⟩

#print axioms bounded_representatives
end Helmholtz.WFA2
end
