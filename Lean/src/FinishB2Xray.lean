import FinishB1Polar
import FinishB1Launch
import FinishB4Open
import NextB1Ready
import P1S5RaySize

/-! main.tex, Lemma 5.5, lines 1627–1685. The assumptions are
the linear-growth Peano theorem and the three single-metric
Jacobi and Santaló formulas of NextB1Formulas. All choices for the
closed family precede the choices of a metric, a contrast, and its
measurable representative. This argument uses neither stationary
phase nor the smooth approximation of the prior. -/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Prior
open Helmholtz.Simple.Upper Helmholtz.Simple.Upper.Incoming
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Concentration.Shortening.Rounding.Coarse (LinearPeano)
open Helmholtz.Simple.Diff.Smoothing (simple_open)
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 1024

variable {S : Set Medium} {γ : ℝ} {hs : SimpleFamily S}

theorem ray_input_on_collar (hp : LinearPeano) (hj : JacobiSignFormula)
    (hf : PolarJacobiFormula) (ht : SantaloIdentity)
    (d : Collar hs γ) (hne : S.Nonempty) :
    RayInput S (1+γ) (actualFlow (1+γ)) (actualExit (1+γ)) (actualTransform (1+γ)) := by
  have h := d.polar hj (d.jets hne)
  let s := instrument γ 1 1 d.pos one_pos
  have hA : Aligned s (1+3*γ) :=
    ⟨by change 1+γ < 1+3*γ; linarith [d.pos],rfl,rfl,rfl⟩
  obtain ⟨⟨cy⟩,_⟩ := h.atlas (s:=s) hne hA.radius hA.jacobi
    (h.fan hf ht hne hA) (d.launch (simple_open hp) ht)
  exact cy.input

theorem lemma_5_5_at_collar (hp : LinearPeano) (hj : JacobiSignFormula)
    (hf : PolarJacobiFormula) (ht : SantaloIdentity)
    (d : Collar hs γ) (hne : S.Nonempty) :
    let b := 1+γ
    ∃ C : ℝ, 0 < C ∧ ∀ n ∈ S, ∀ v : Contrast, Supported v →
      ∀ f : Plane → ℝ, Measurable f → f =ᵐ[volume] (v : Plane → ℝ) →
      (∀ᵐ q ∂incomingMeasure b, IntegrableOn
        (fun t => f (actualFlow b n q t).1 / n.n (actualFlow b n q t).1) (Icc 0 (actualExit b n q))) ∧
      MemLp (rayIntegral n (actualFlow b) (actualExit b) f) 2 (incomingMeasure b) ∧
      negativeHalf v ≤ C * raySize b n f := by
  have h := ray_input_on_collar hp hj hf ht d hne
  obtain ⟨C,hC,hb⟩ := h.2.2.2
  refine ⟨C,hC,?_⟩
  intro n hn v hv f hm he
  obtain ⟨hi,hL,he'⟩ := actual_size h hn hv hm he
  refine ⟨hi,hL,?_⟩
  rw [he']
  exact hb n hn v hv

theorem lemma_5_5_family (hp : LinearPeano) (hj : JacobiSignFormula)
    (hf : PolarJacobiFormula) (ht : SantaloIdentity) (hs : SimpleFamily S) :
    ∃ b C : ℝ, 1 < b ∧ 0 < C ∧ ∀ n ∈ S, ∀ v : Contrast, Supported v →
      ∀ f : Plane → ℝ, Measurable f → f =ᵐ[volume] (v : Plane → ℝ) →
      (∀ᵐ q ∂incomingMeasure b, IntegrableOn
        (fun t => f (actualFlow b n q t).1 / n.n (actualFlow b n q t).1) (Icc 0 (actualExit b n q))) ∧
      MemLp (rayIntegral n (actualFlow b) (actualExit b) f) 2 (incomingMeasure b) ∧
      negativeHalf v ≤ C * raySize b n f := by
  by_cases hne : S.Nonempty
  · obtain ⟨γ,d⟩ := collar_exists hs hne
    obtain ⟨C,hC,hb⟩ := lemma_5_5_at_collar hp hj hf ht d hne
    exact ⟨1+γ,C,lt_add_of_pos_right _ d.pos,hC,hb⟩
  exact ⟨2,1,by norm_num,one_pos,fun n hn => (hne ⟨n,hn⟩).elim⟩

#print axioms ray_input_on_collar
#print axioms lemma_5_5_at_collar
#print axioms lemma_5_5_family
end Helmholtz.Interfaces.RayForms
end
