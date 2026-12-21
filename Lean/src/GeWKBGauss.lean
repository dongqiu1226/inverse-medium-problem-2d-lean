import GeWKBOrthogonal

/-!
Lemma 5.2, line 1513. Classification C.
On each ray the Gauss pairing is propagated from the fixed source.
The pointwise argument includes arbitrarily short positive segments.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

open Helmholtz.Concentration.BTwo

variable {X : ChartMap} {n : ScalarField} {s t θ : ℝ}

def GeodesicAt (n : ScalarField) (X : ChartMap) (s θ : ℝ) :=
  SmoothChart X s θ ∧ DifferentiableAt ℝ n (X s θ) ∧ 0 < n (X s θ) ∧
    (∀ᶠ u in 𝓝 θ, opticalSpeed n X s u = 1) ∧ EulerAt n X s θ

theorem GeodesicAt.speed (h : GeodesicAt n X s θ) :
    n (X s θ)*‖radial X s θ‖^2 = 1 := by
  rw [← real_inner_self_eq_norm_sq]
  exact h.2.2.2.1.self_of_nhds

theorem GeodesicAt.gauss (h : GeodesicAt n X s θ) :
    HasDerivAt (gaussPair n X θ) 0 s := by
  have he := speed_derivative h.1 h.2.1 h.2.2.2.1.self_of_nhds h.2.2.2.1
  have hv := (horizontal (H := angular X) h.1.angular.1).differentiableAt.hasDerivAt
  have hn := h.2.2.1
  have hg : HasDerivAt (gaussPair n X θ)
      (inner ℝ ((1/(2*n (X s θ))) • grad n (X s θ)) (angular X s θ) +
        inner ℝ (momentumField n X s θ) (radial (angular X) s θ)) s :=
    pair_derivative h.2.2.2.2 hv
  convert hg using 1
  rw [real_inner_smul_left,grad_eval,momentumField,real_inner_smul_left,← h.1.interchange]
  field_simp
  <;> linarith only [he]

def GeodesicSegment (n : ScalarField) (X : ChartMap) (s θ : ℝ) :=
  angular X 0 θ = 0 ∧ ∀ t ∈ Icc (0:ℝ) s, GeodesicAt n X t θ

theorem GeodesicSegment.orthogonal (h : GeodesicSegment n X s θ)
    (ht : t ∈ Icc (0:ℝ) s) :
    inner ℝ (radial X t θ) (angular X t θ) = 0 := by
  have hz : gaussPair n X θ 0 = 0 := by rw [gaussPair,h.1,inner_zero_right]
  have hh : gaussPair n X θ t = 0 := by
    rcases ht.1.eq_or_lt with he|he
    · rwa [← he]
    have hd (u : ℝ) (hu : u ∈ Icc (0:ℝ) t) :=
      (h.2 u (Icc_subset_Icc le_rfl ht.2 hu)).gauss
    obtain ⟨z,hz',he'⟩ := exists_deriv_eq_slope (gaussPair n X θ) he
      (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt)
    rw [(hd z (Ioo_subset_Icc_self hz')).deriv,hz,sub_zero,sub_zero] at he'
    exact (div_eq_zero_iff.mp he'.symm).resolve_right he.ne'
  rw [gaussPair,momentumField,real_inner_smul_left] at hh
  exact (mul_eq_zero.mp hh).resolve_left (h.2 t ht).2.2.1.ne'

#print axioms GeodesicAt.speed
#print axioms GeodesicAt.gauss
#print axioms GeodesicSegment.orthogonal
end Helmholtz.Paper.WKB
end
