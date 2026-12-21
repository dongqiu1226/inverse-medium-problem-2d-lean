import CnOutgoingResidual

/-!
Paper 141–165 and 530–545. The fixed-coefficient source bound below is a
classical input at just one frequency and one observation radius at a time.
It controls continuity in incidence. Its constants do not enter the comparison
inequality. In particular this step does not require the uniform Lemma 2.2.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison


def LocalSource (n : Medium) (k : ℝ) :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧
    ∀ v : Field, ContDiff ℝ 2 v → Sommerfeld k v →
    (∀ x, 1 < ‖x‖ → residual n k v x = 0) →
    ∀ B : ℝ, 0 < B → (∀ x, ‖x‖ ≤ 1 → ‖residual n k v x‖ ≤ B) →
    ∀ x, ‖x‖ ≤ R → ‖v x‖ ≤ C*B

variable {F : Forward} {n : Medium} {k : ℝ} {u : TotalField}

theorem source_uniform (hn : Continuous n) (k α : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, dist β α < δ →
      ∀ x : Plane, ‖x‖ ≤ 1 → ‖sourceValue n k β x-sourceValue n k α x‖ ≤ ε := by
  let S := Metric.closedBall (0:Plane) 1 ×ˢ Metric.closedBall α 1
  have hs : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hc : Continuous (fun p : Plane × ℝ ↦ sourceValue n k p.2 p.1) := by
    unfold sourceValue
    exact (continuous_const.mul (continuous_const.sub
      (Complex.continuous_ofReal.comp (hn.comp continuous_fst)))).mul (incident_joint k)
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hc.continuousOn) ε he
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro β hβ x hx
  have hx₁ : x ∈ Metric.closedBall (0:Plane) 1 := by simpa [Metric.mem_closedBall] using hx
  have hβ₁ : β ∈ Metric.closedBall α 1 :=
    Metric.mem_closedBall.mpr (hβ.le.trans (min_le_right _ _))
  have hd : dist (x,β) (x,α) < δ := by
    rw [Prod.dist_eq,dist_self]
    exact max_lt hδ (hβ.trans_le (min_le_left _ _))
  have hd' := h (x,β) ⟨hx₁,hβ₁⟩ (x,α) ⟨hx₁,Metric.mem_closedBall_self zero_le_one⟩ hd
  rw [dist_eq_norm] at hd'
  exact hd'.le

theorem Physical.angle_uniform (h : Physical F n k u)
    (hn : Continuous n) (hf : ∀ x, 1 < ‖x‖ → n x = 1) (hc : LocalSource n k)
    (α : ℝ) {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, dist β α < δ →
      ∀ x : Plane, ‖x‖ ≤ R → dist (scatter k u β x) (scatter k u α x) ≤ ε := by
  obtain ⟨C,hC,hb⟩ := hc R hR
  have he' := div_pos he hC
  obtain ⟨δ,hδ,hd⟩ := source_uniform hn k α he'
  refine ⟨δ,hδ,?_⟩
  intro β hβ x hx
  obtain ⟨hd₁,hg,hr⟩ := h.difference β α
  rw [dist_eq_norm]
  have heq : C*(ε/C) = ε := by field_simp
  apply le_trans _ heq.le
  refine hb _ hd₁ hg ?_ _ he' ?_ x hx
  · intro y hy
    rw [hr]
    simp [sourceValue,hf y hy]
  · intro y hy
    rw [hr]
    exact hd _ hβ _ hy

#print axioms source_uniform
#print axioms Physical.angle_uniform

end Helmholtz.Direct.Comparison
end
