import GeSimpleInput

/-!
Appendix B.2, lines 2952–2958 and 2982. Classification A/C.
Local product regularity and spatial differentiation of the prescribed
metric polynomial. The parameter may be any real number, including
zero.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

variable {μ : MetricJet} {J : ℕ} {z : Plane} {h s : ℝ}

theorem scaled_continuous (hm : MetricSmooth J μ) (h : ℝ) (hz : z ∈ U)
    (s : ℝ) : NearC (J+3) (Function.uncurry (scaledMetric μ J h)) (z,s) := by
  let term (i : ℕ) (p : Point) := (p.2 / h)^i * μ i p.1
  have each (i : ℕ) (hi : i ≤ J) : NearC (J+3) (term i) (z,s) := by
    have ha : ContDiff ℝ (J+3 : ℕ) (fun p : Point ↦ (p.2 / h)^i) := by
      simp only [div_eq_mul_inv]
      fun_prop
    have hp : NearC (J+3) (fun p : Point ↦ p.1) (z,s) :=
      NearC.of_contDiff contDiff_fst _
    filter_upwards [(hm.local_at hi hz).comp hp] with p hq
    exact ha.contDiffAt.mul hq
  suffices H : ∀ S : Finset ℕ, (∀ i ∈ S, i ≤ J) →
      NearC (J+3) (fun p ↦ ∑ i ∈ S, term i p) (z,s) by
    exact H (Finset.range (J+1)) (fun i hi ↦ Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty]
    exact NearC.of_contDiff contDiff_const _
  | @insert i S hi ih =>
    intro hS
    simp only [Finset.sum_insert hi]
    filter_upwards [each i (hS _ (Finset.mem_insert_self _ _)),
      ih (fun k hk ↦ hS k (Finset.mem_insert_of_mem hk))] with p ha hb
    exact ha.add hb

theorem scaled_window (hm : MetricSmooth J μ) (h : ℝ) :
    WindowC (J+3) (scaledMetric μ J h) :=
  fun _ hz s _ ↦ scaled_continuous hm h hz s

theorem spatial_metric (hm : MetricSmooth J μ) (hz : z ∈ U) (u : ℝ) :
    HasFDerivAt (fun y ↦ metricValue μ J y u)
      (∑ i ∈ Finset.range (J+1), u^i • fderiv ℝ (μ i) z) z := by
  suffices H : ∀ S : Finset ℕ, (∀ i ∈ S, i ≤ J) →
      HasFDerivAt (fun y ↦ ∑ i ∈ S, u^i * μ i y)
        (∑ i ∈ S, u^i • fderiv ℝ (μ i) z) z by
    exact H (Finset.range (J+1)) (fun i hi ↦ Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty]
    exact hasFDerivAt_const _ _
  | @insert i S hi ih =>
    intro hS
    have hi' := (hm.local_at (hS i (Finset.mem_insert_self _ _)) hz).diff (by omega)
    simp only [Finset.sum_insert hi]
    have ha := hi'.hasFDerivAt.const_smul (u^i)
    exact ha.add (ih (fun k hk ↦ hS k (Finset.mem_insert_of_mem hk)))

theorem canonical_force (hm : MetricSmooth J μ) (hz : z ∈ U) (u : ℝ) (l : Fin 2) :
    fderiv ℝ (fun y ↦ metricValue μ J y u) z (basisVec l) / 2 =
      force μ J z l u := by
  rw [(spatial_metric hm hz u).fderiv,ContinuousLinearMap.sum_apply,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

#print axioms scaled_continuous
#print axioms scaled_window
#print axioms spatial_metric
#print axioms canonical_force
end Helmholtz.Concentration.BTwo.Ge
end
