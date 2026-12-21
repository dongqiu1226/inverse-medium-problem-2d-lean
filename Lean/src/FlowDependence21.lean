import OpenGronwall21
import RayField21

/-! A compact neighborhood is needed around a single reference arc.
No a priori uniform confinement of neighboring rays is assumed. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {M : Model ℂ} {a : ℝ} {f : ℂ → Triple}
    {D : Set ℂ} {k : ℕ → ℝ} {A : Op ℂ LocalOp} {p : Transfer ν M a D f}
    {S : SphereChart (Waves ν)} {Q B : Family (Waves ν)}
set_option maxHeartbeats 2000000

open Metric

theorem smooth_dependence : SmoothDependence := by
  intro g U ho hg T ht K _ Y sol
  apply Metric.continuousOn_iff.mpr
  rintro ⟨x,t⟩ ⟨hx,ht'⟩ ε he
  have c := (sol x hx).2.1
  have compact := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).image_of_continuousOn c
  obtain ⟨δ,hδ,hsub⟩ := compact.exists_cthickening_subset_open ho
    (show Y x '' Icc 0 T ⊆ U from (sol x hx).2.2.1.image_subset)
  let W := cthickening δ (Y x '' Icc 0 T)
  have hw : IsCompact W := compact.cthickening
  have localLip : LocallyLipschitzOn W (hamiltonField g) := by
    intro z hz
    obtain ⟨L,V,hV,hL⟩ := (field_regular (hg _ (hsub hz))).exists_lipschitzOnWith
    exact ⟨L,V,mem_nhdsWithin_of_mem_nhds hV,hL⟩
  obtain ⟨L,hL⟩ := localLip.exists_lipschitzOnWith_of_compact hw
  obtain ⟨η,hη,hs⟩ := Metric.continuousOn_iff.mp c t ht' (ε/2) (half_pos he)
  let r := min δ (ε/2)
  have hr : 0 < r := lt_min hδ (half_pos he)
  refine ⟨min η (r / Real.exp (L*T)),by positivity,?_⟩
  rintro ⟨z,s⟩ ⟨hz,hs'⟩ hd
  rw [Prod.dist_eq] at hd
  have hds := (le_max_right _ _).trans_lt (lt_min_iff.mp hd).1
  have hdz := (le_max_left _ _).trans_lt (lt_min_iff.mp hd).2
  have init : ‖Y z 0 - Y x 0‖ < r / Real.exp (L*T) := by
    rw [(sol z hz).1,(sol x hx).1,← dist_eq_norm]
    exact hdz
  have zc := (sol z hz).2.1
  have close := before_exit ht L.coe_nonneg hr (zc.sub c)
    (v:=fun u => hamiltonField g (Y z u) - hamiltonField g (Y x u))
    (fun u hu => (solve_ray hg (sol z hz) u hu).sub (solve_ray hg (sol x hx) u hu))
    (by
      intro u hu hu'
      have hy : Y x u ∈ Y x '' Icc 0 T := ⟨u,Ioo_subset_Icc_self hu,rfl⟩
      have hzW : Y z u ∈ W := mem_cthickening_of_dist_le _ (Y x u) _ _ hy
        (by rw [dist_eq_norm]; exact (hu'.le.trans (min_le_left _ _)))
      have hxW : Y x u ∈ W := mem_cthickening_of_dist_le _ _ _ _ hy (by simpa using hδ.le)
      simpa only [dist_eq_norm,Pi.sub_apply] using hL.dist_le_mul _ hzW _ hxW)
    init s hs'
  refine (dist_triangle (Y z s) (Y x s) (Y x t)).trans_lt ?_
  have h1 : dist (Y z s) (Y x s) < ε/2 := by
    rw [dist_eq_norm]
    exact close.trans_le (min_le_right _ _)
  exact (add_lt_add h1 (hs s hs' hds)).trans_eq (add_halves ε)

#print axioms smooth_dependence
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
