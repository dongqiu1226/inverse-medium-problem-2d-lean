import GeWKBInside

/-!
Lemma 5.2, lines 1526–1527. Classification A/C.
Local linearity at the patch preserves the sign convention of
LocalResolvent. No derivatives at the source are evaluated.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

abbrev IncidentField := Plane → ℂ

variable {u v : IncidentField} {x : Plane}

theorem LocalC.add (hu : LocalC u x) (hv : LocalC v x) :
    LocalC (fun z ↦ u z + v z) x := by
  filter_upwards [hu,hv] with z hz hz'
  exact hz.add hz'

theorem LocalC.sub (hu : LocalC u x) (hv : LocalC v x) :
    LocalC (fun z ↦ u z - v z) x := by
  filter_upwards [hu,hv] with z hz hz'
  exact hz.sub hz'

theorem dirOne_sub (hu : LocalC u x) (hv : LocalC v x) (i : Fin 2) :
    dirOne (fun z ↦ u z - v z) x i = dirOne u x i - dirOne v x i := by
  change fderiv ℝ (u - v) x (basisVec i) = _
  rw [(hu.diff.hasFDerivAt.sub hv.diff.hasFDerivAt).fderiv] <;> rfl

theorem complexLaplace_add (hu : LocalC u x) (hv : LocalC v x) :
    complexLaplace (fun z ↦ u z + v z) x = complexLaplace u x + complexLaplace v x := by
  have he (i : Fin 2) :
      dirTwo (fun z ↦ u z + v z) x i = dirTwo u x i + dirTwo v x i :=
    ((hu.add hv).axis_jet i).second_unique ((hu.axis_jet i).add (hv.axis_jet i))
  rw [complexLaplace_two,complexLaplace_two u,complexLaplace_two v,he,he]
  ring

theorem negative_add (n : ScalarField) (k : ℝ) (hu : LocalC u x) (hv : LocalC v x) :
    negativeHelmholtz n k (fun z ↦ u z+v z) x =
      negativeHelmholtz n k u x + negativeHelmholtz n k v x := by
  simp only [negativeHelmholtz,complexLaplace_add hu hv]
  ring

theorem negative_sub (n : ScalarField) (k : ℝ) (hu : LocalC u x) (hv : LocalC v x) :
    negativeHelmholtz n k (fun z ↦ u z-v z) x =
      negativeHelmholtz n k u x - negativeHelmholtz n k v x := by
  have h := negative_add n k (hu.sub hv) hv
  simp only [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

#print axioms LocalC.add
#print axioms LocalC.sub
#print axioms dirOne_sub
#print axioms complexLaplace_add
#print axioms negative_add
#print axioms negative_sub
end Helmholtz.Paper.WKB
end
