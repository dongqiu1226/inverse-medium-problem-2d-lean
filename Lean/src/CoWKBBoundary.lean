import CoWKBRestore

/-! Lemmas 5.2 and 5.4. Use one real phase, the actual observation and
the same unnormalized arclength measure in both statements. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal ComplexConjugate
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.ContinuousBand
open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent

def traceCost (r P A D : ℝ) :=
  uniformCost (edgeMeasure (arcLength r)) (edgeMeasure (arcLength r)) (P*A) D

theorem boundary_remainder {E : Set Pair} {k l r P A D : ℝ}
    {τ a b c : Phase} {U : Signal} {u : ℝ → Wave}
    (hk : 1 ≤ k) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hi : diskInequalities l r P) (he : MeasurableSet E)
    (hu : ∀ᵐ t ∂edgeMeasure (arcLength r),
      Continuous (u t) ∧ scaledH2 l (1/k) (u t) (A/(k*Real.sqrt k)))
    (hr : AEStronglyMeasurable (Function.uncurry (restored k τ a b U))
      (endpoints (arcLength r)))
    (hb : ∀ z ∈ E, |c z.1 z.2-b z.1 z.2| ≤ D*(Real.sqrt k)⁻¹)
    (hU : ∀ z ∈ E, U z.1 z.2 =
      wkb k (τ z.1 z.2) (a z.1 z.2) (c z.1 z.2) - u z.2 (boundaryPoint r z.1)) :
    remBound (arcLength r) k (traceCost r P A D) E (restored k τ a b U) := by
  let μ := edgeMeasure (arcLength r)
  letI : IsFiniteMeasure μ := ⟨by
    simp [μ,edgeMeasure,Measure.restrict_apply,Real.volume_Ioc]⟩
  have hk' : 0 < k := by linarith
  let v := fun z : Pair ↦ u z.2 (boundaryPoint r z.1)
  have hv : ∀ᵐ t ∂μ, squareBound μ (fun s ↦ v (s,t)) (P*A/k) := by
    filter_upwards [hu] with t ht
    exact (scale_trace hi hk ha ht.1 ht.2).1
  apply integrated_rate (μ:=μ) (ν:=μ) (v:=v)
    (f:=Function.uncurry (restored k τ a b U)) hk' he hr hv hd
  intro z hz
  exact (restore_error (z:=z) hk' (hb z hz) (hU z hz)).trans
    (add_le_add le_rfl (sqrt_loss hk hd))

#print axioms boundary_remainder
end Helmholtz.Paper.WKB
end
