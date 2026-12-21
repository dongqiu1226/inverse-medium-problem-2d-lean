import CoExcludedJets
import EndpointSegment

/-! Lemma 5.9, lines 3169–3185. Identify the excluded pair in arclength coordinates
with the scaled affine line. The order of the two endpoints is arbitrary. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate ContDiff Polynomial
namespace Helmholtz.Concentration.MetricPair

open Helmholtz.Concentration.Lines Helmholtz.Concentration.Lines.Endpoint


def aligned (z z' : Plane) (θ : ℝ) := ‖z'-z‖ • direction θ = z'-z

theorem aligned_components {z z' : Plane} {θ : ℝ} (ht : aligned z z' θ) :
    ‖z'-z‖ * Real.cos θ = z' 0-z 0 ∧ ‖z'-z‖ * Real.sin θ = z' 1-z 1 := by
  constructor
  · simpa [direction] using congrArg (fun v : Plane ↦ v 0) ht
  simpa [direction] using congrArg (fun v : Plane ↦ v 1) ht

theorem common_intercept {z z' : Plane} {θ : ℝ} (ht : aligned z z' θ) :
    intercept z' θ = intercept z θ := by
  obtain ⟨hx,hy⟩ := aligned_components ht
  unfold intercept
  linear_combination Real.sin θ * hx - Real.cos θ * hy

theorem nonvertical {z z' : Plane} {θ : ℝ} (ht : aligned z z' θ)
    (hx : z 0 ≠ z' 0) : Real.cos θ ≠ 0 := by
  intro h
  have he := (aligned_components ht).1
  rw [h,mul_zero] at he
  exact hx (sub_eq_zero.mp he.symm).symm

theorem meets_intercept {R u θ p : ℝ} (hc : Real.cos θ ≠ 0)
    (hp : intercept (circlePoint R u) θ = p) :
    meets R !₂[Real.tan θ,p/Real.cos θ] u := by
  subst p
  simp [meets,intercept,circlePoint,Real.tan_eq_sin_div_cos]
  field_simp
  ring

theorem scaled_chord {R θ : ℝ} {uv : ℝ × ℝ}
    (ht : aligned (circlePoint R uv.1) (circlePoint R uv.2) θ)
    (hx : xcoord R uv.1 ≠ xcoord R uv.2) (h : ℝ) :
    slopePair h θ (intercept (circlePoint R uv.1) θ) = h⁻¹ • chordLine R uv := by
  have hc := nonvertical ht (by simpa [circlePoint] using hx)
  have hs := unique_secant (meets_intercept (u:=uv.1) (R:=R) hc rfl)
    (meets_intercept hc (common_intercept ht)) hx
  rw [show chordLine R uv = _ from hs]
  ext i
  fin_cases i <;> simp [slopePair,div_eq_mul_inv] <;> ring

/-- No lower bound on the distance from the exceptional set is used. -/
theorem chord_jets {R h m θ κ c : ℝ} {r D : ℕ} {G : Plane → ℂ}
    {q : Plane → ℝ} {uv : ℝ × ℝ} (hw : AreaWitness c r D q G)
    (hh : 0 < h) (hu : canonical R uv)
    (ho : uv ∉ boundaryException R (profileException q h⁻¹))
    (ht : aligned (circlePoint R uv.1) (circlePoint R uv.2) θ) :
    let a := generator G κ h m
    Real.cos θ ≠ 0 ∧
    ∀ z ∈ ({circlePoint R uv.1, circlePoint R uv.2} : Set Plane), ∀ j k : ℕ,
      iteratedDeriv k (atPoint a j z) θ = iteratedDeriv k (atPoint (flipGen a) j z) θ := by
  have hx : xcoord R uv.1 ≠ xcoord R uv.2 := fun h ↦ ho ⟨hu,Or.inl h⟩
  have hc := nonvertical ht (by simpa [circlePoint] using hx)
  refine ⟨hc,?_⟩
  intro z hz j k
  apply generator_jets hw hh hc
  have he : intercept z θ = intercept (circlePoint R uv.1) θ := by
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · rfl
    rw [mem_singleton_iff.mp hz,common_intercept ht]
  rw [he,scaled_chord ht hx]
  exact fun hm ↦ ho ⟨hu,Or.inr hm⟩

#print axioms aligned_components
#print axioms common_intercept
#print axioms nonvertical
#print axioms meets_intercept
#print axioms scaled_chord
#print axioms chord_jets
end Helmholtz.Concentration.MetricPair
end
