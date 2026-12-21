import PackedNorm21
import TestProducts21

/-! Conversely the compact multiplier rule gives the exact-test rule
without adding a uniform estimate in the choice of test symbol. -/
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


theorem products_of_action (hA : ZeroEstimate A) (hp : ∀ n, 0 < scale k n)
    (hz : Tendsto (scale k) atTop (𝓝 0)) (act : CompactAction A p S k) :
    TestProducts A p S k := by
  intro g hg K hK hpd hzero jets u v hu hv C hC φ s L hs
  let U := packed A p k φ s
  let V := fun n => (U n).comp (C n)
  obtain ⟨ha,hsub,hcore⟩ := act g hg K hK hpd hzero jets u v hu hv C hC U
    (packed_test hA hp hz hs)
  refine ⟨ha.2,?_⟩
  intro b hb W ho _ hh x hx
  have germ : x ∈ Germ A p S k U b :=
    ⟨s,exact_rep hs,W,ho,hx,hh.mono (fun n hn y hy => (hn y hy).1)⟩
  rcases hb with rfl|rfl
  · change x ∈ Germ A p S k V 0
    by_contra hn
    exact hsub hn germ
  · exact hcore x germ ⟨W,ho.mem_nhds hx,hh.mono
      (fun n hn y hy => (hn y hy).2.resolve_left one_ne_zero)⟩

theorem test_criterion (hA : ZeroEstimate A) (d : Resolution S)
    (hk : ∀ n, 1 ≤ k n) (hz : Tendsto (scale k) atTop (𝓝 0)) :
    CompactAction A p S k ↔ TestProducts A p S k :=
  ⟨products_of_action hA (fun n => inv_pos.mpr (zero_lt_one.trans_le (hk n))) hz,
    action_from_tests d hk⟩

#print axioms test_criterion
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
