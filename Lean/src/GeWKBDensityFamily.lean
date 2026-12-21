import GeWKBSourceCoordinates

/-!
Lemma 5.2, lines 1499–1502. Classification C.
On a compact set of incoming parameters away from zero, ordinary
C¹ convergence of the charts and positivity on the closure suffice.
The uniform Jacobi lower bound is obtained at a minimum.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

variable {ι : Type*} [TopologicalSpace ι]

def densityAt (n : ι → ScalarField) (X : ι → ChartMap)
    (s θ : ι → ℝ) (i : ι) := angularDensity (n i) (X i) (s i) (θ i)

theorem compact_positive {K : Set ι} (hk : IsCompact K)
    {f : ι → ℝ} (hc : ContinuousOn f K) (hp : ∀ i ∈ K, 0 < f i) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ i ∈ K, c ≤ f i ∧ f i ≤ C := by
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨1,1,zero_lt_one,zero_lt_one,by simp [h]⟩
  obtain ⟨i,hi,hm⟩ := hk.exists_isMinOn h hc
  obtain ⟨j,hj,hM⟩ := hk.exists_isMaxOn h hc
  exact ⟨f i,f j,hp i hi,hp j hj,fun u hu ↦ ⟨hm hu,hM hu⟩⟩

theorem uniform_density {K : Set ι} (hk : IsCompact K)
    {n : ι → ScalarField} {X : ι → ChartMap} {y : ι → Plane} {T s θ : ι → ℝ}
    {r : ℝ} (hr : 0 < r)
    (hf : ∀ i ∈ K, Fan (n i) (X i) (y i) (T i))
    (hn : ∀ i ∈ K, FlatOutside (n i))
    (hd : ∀ i ∈ K, 1+r < ‖y i‖)
    (hs : ∀ i ∈ K, s i ∈ Ico r (T i))
    (hconj : ∀ i ∈ K, ∀ t ∈ Icc r (s i), angular (X i) t (θ i) ≠ 0)
    (hm : ContinuousOn (fun i ↦ n i (X i (s i) (θ i))) K)
    (hu : ContinuousOn (fun i ↦ radial (X i) (s i) (θ i)) K)
    (hv : ContinuousOn (fun i ↦ angular (X i) (s i) (θ i)) K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ i ∈ K, c ≤ densityAt n X s θ i ∧ densityAt n X s θ i ≤ C := by
  have hc : ContinuousOn (densityAt n X s θ) K :=
    hm.mul (hv.inner (quarter.continuous.comp_continuousOn hu))
  apply compact_positive hk hc
  intro i hi
  exact (hf i hi).positive (hn i hi) ⟨hr,(hs i hi).1⟩
    (hs i hi).2 (hd i hi) (hconj i hi)

#print axioms compact_positive
#print axioms uniform_density
end Helmholtz.Paper.WKB
end
