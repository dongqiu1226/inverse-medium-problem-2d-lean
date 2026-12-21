import GeWKBLinear

/-!
Lemma 5.2, lines 1526–1527. Classification C.
At the source collar the cutoff selects the free solution inside and
the smoothed parametrix outside. The commutator involves only the
difference of their fields and first derivatives.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

def cutWave (χ : ScalarField) (u : IncidentField) (z : Plane) := (χ z:ℂ)*u z
def patch (χ : ScalarField) (u v : IncidentField) (z : Plane) :=
  v z + cutWave χ (fun w ↦ u w-v w) z

def crossDerivative (χ : ScalarField) (u : IncidentField) (x : Plane) :=
  ∑ i : Fin 2, ((dirOne χ x i : ℝ) : ℂ)*dirOne u x i

variable {χ n : ScalarField} {u v : IncidentField} {x : Plane}

theorem LocalC.cut (hχ : LocalC χ x) (hu : LocalC u x) : LocalC (cutWave χ u) x := by
  filter_upwards [hχ,hu] with z h h'
  unfold cutWave
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z h).mul h'

theorem cut_trace (hχ : LocalC χ x) (hu : LocalC u x) :
    complexLaplace (cutWave χ u) x = (χ x:ℂ)*complexLaplace u x +
      (laplace χ x:ℂ)*u x + 2*crossDerivative χ u x := by
  have hh (i : Fin 2) :
      dirTwo (cutWave χ u) x i =
      ((dirTwo χ x i : ℝ) : ℂ)*u x + 2*((dirOne χ x i : ℝ) : ℂ)*dirOne u x i +
        (χ x:ℂ)*dirTwo u x i := by
    have h := ((hχ.cut hu).axis_jet i).second_unique
      ((hχ.axis_jet i).embed.mul (hu.axis_jet i))
    simpa only [Function.comp_apply,lineAxis_zero] using h
  rw [complexLaplace_two,hh,hh,complexLaplace_two,laplace_two,
    crossDerivative,Fin.sum_univ_two]
  unfold dirTwo
  push_cast
  ring

theorem negative_cut (n : ScalarField) (k : ℝ) (hχ : LocalC χ x) (hu : LocalC u x) :
    negativeHelmholtz n k (cutWave χ u) x =
      (χ x:ℂ)*negativeHelmholtz n k u x -
      ((laplace χ x:ℂ)*u x + 2*crossDerivative χ u x) := by
  rw [negativeHelmholtz,cut_trace hχ hu,negativeHelmholtz,cutWave]
  ring

theorem negative_patch {k : ℝ} (hχ : LocalC χ x) (hu : LocalC u x) (hv : LocalC v x)
    (h₀ : negativeHelmholtz n k v x = 0) :
    negativeHelmholtz n k (patch χ u v) x =
      (χ x:ℂ)*negativeHelmholtz n k u x -
      ((laplace χ x:ℂ)*(u x-v x) + 2*crossDerivative χ (fun z ↦ u z-v z) x) := by
  unfold patch
  rw [negative_add n k hv (hχ.cut (hu.sub hv)),negative_cut n k hχ (hu.sub hv),
    negative_sub n k hu hv,h₀,sub_zero,zero_add]

theorem patch_zero (u v : IncidentField) (h : χ x = 0) : patch χ u v x = v x := by
  simp [patch,cutWave,h]

theorem patch_one (u v : IncidentField) (h : χ x = 1) : patch χ u v x = u x := by
  simp [patch,cutWave,h]

#print axioms LocalC.cut
#print axioms cut_trace
#print axioms negative_cut
#print axioms negative_patch
#print axioms patch_zero
#print axioms patch_one
end Helmholtz.Paper.WKB
end
