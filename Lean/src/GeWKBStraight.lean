import GeWKBFlatTrace

/-!
Lemma 5.2, lines 1504–1506 and 1529. Classification C.
In the exterior the Cartesian momentum has zero derivative. Integrate
first the momentum and then the velocity on the same interval.
No regularity outside the given closed time window is used.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

open Helmholtz.Concentration.BTwo

variable {n : ScalarField} {X : ChartMap} {s t θ : ℝ} {x y : Plane}

def FlatOutside (n : ScalarField) := ∀ x : Plane, 1 ≤ ‖x‖ → n x = 1

theorem FlatOutside.zero (h : FlatOutside n) (hx : 1 < ‖x‖) : grad n x = 0 := by
  have he : n =ᶠ[𝓝 x] (fun _ ↦ 1) :=
    (continuous_norm.tendsto x |>.eventually (Ioi_mem_nhds hx)).mono
      (fun z hz ↦ h z (le_of_lt hz))
  unfold grad
  rw [he.fderiv_eq]
  ext i
  fin_cases i <;> simp

theorem path_affine {f : ℝ → Plane} {v : Plane} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt f v s) :
    f b = f a + (b-a) • v := by
  have hi : IntervalIntegrable (fun _ ↦ v) volume a b := intervalIntegrable_const
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd hi
  rw [intervalIntegral.integral_const] at hh
  rw [hh]
  abel

theorem GeodesicSegment.position_cont (h : GeodesicSegment n X s θ) :
    ContinuousOn (fun u ↦ X u θ) (Icc (0:ℝ) s) :=
  fun u hu ↦ (horizontal (H := X) (h.2 _ hu).1.1.self_of_nhds).continuousAt.continuousWithinAt

theorem GeodesicSegment.momentum_cont (h : GeodesicSegment n X s θ) :
    ContinuousOn (fun u ↦ momentumField n X u θ) (Icc (0:ℝ) s) := by
  intro u hu
  have hd := (h.2 u hu).2.2.2.2
  unfold EulerAt at hd
  exact hd.continuousAt.continuousWithinAt

theorem GeodesicSegment.exterior (h : GeodesicSegment n X s θ)
    (hn : FlatOutside n) (ht : t ∈ Icc (0:ℝ) s)
    (hf : ∀ u ∈ Ioo (0:ℝ) t, 1 < ‖X u θ‖) :
    X t θ = X 0 θ + t • momentumField n X 0 θ := by
  have hp (u : ℝ) (hu : u ∈ Ioo (0:ℝ) t) :
      momentumField n X u θ = momentumField n X 0 θ := by
    have hh : Icc (0:ℝ) u ⊆ Icc 0 s := Icc_subset_Icc le_rfl (hu.2.le.trans ht.2)
    have hd (v : ℝ) (hv : v ∈ Ioo (0:ℝ) u) :
        HasDerivAt (fun w ↦ momentumField n X w θ) 0 v := by
      have hv' := (h.2 v (hh (Ioo_subset_Icc_self hv))).2.2.2.2
      unfold EulerAt at hv'
      rwa [hn.zero (hf v ⟨hv.1,hv.2.trans hu.2⟩),smul_zero] at hv'
    simpa using path_affine hu.1.le (h.momentum_cont.mono hh) hd
  have hv (u : ℝ) (hu : u ∈ Ioo (0:ℝ) t) :
      HasDerivAt (fun w ↦ X w θ) (momentumField n X 0 θ) u := by
    rw [← hp u hu,momentumField,hn _ (hf u hu).le,one_smul]
    exact (horizontal (H := X)
      (h.2 u ⟨hu.1.le,hu.2.le.trans ht.2⟩).1.1.self_of_nhds).differentiableAt.hasDerivAt
  simpa only [sub_zero] using path_affine ht.1
    (h.position_cont.mono (Icc_subset_Icc le_rfl ht.2)) hv

#print axioms FlatOutside.zero
#print axioms path_affine
#print axioms GeodesicSegment.position_cont
#print axioms GeodesicSegment.momentum_cont
#print axioms GeodesicSegment.exterior
end Helmholtz.Paper.WKB
end
