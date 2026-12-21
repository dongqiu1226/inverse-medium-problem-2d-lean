import ResidualIdeal21

/-! Separate the ordinary smoothing ideal from the product rule on
exact compact operands. No estimate is imposed on the number of
representatives used to witness a local identity. -/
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


def TestComposition (A : Op ℂ LocalOp) (p : Transfer ν M a D f)
    (S : SphereChart (Waves ν)) (k : ℕ → ℝ) :=
  ∀ φ s K, Supported M D φ s K → ∀ ψ t L, Supported M D ψ t L →
    IdentityCover A p S k (packed A p k φ s) (packed A p k ψ t) →
    SemiclassicalResidual S k (restricted (packed A p k φ s) (packed A p k ψ t))

theorem cover_core (h : IdentityCover A p S k Q B) :
    (calculus A p S k).support Q ⊆ (calculus A p S k).core B := by
  obtain ⟨r,s,V,hv,hc,he⟩ := h
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hx)
  exact ⟨s i,(hv i).1,V i,(hv i).2,hi,he.mono fun _ hn => hn i⟩

theorem compose_on_tests (hA : ZeroEstimate A) (d : Resolution S)
    (hk : ∀ n, 1 ≤ k n) (hz : Tendsto (scale k) atTop (𝓝 0))
    (prod : TestComposition A p S k) (ideal : ResidualIdeal A p S k) :
    OrdinaryComposition A p S k := by
  intro Q B hq hb _ hcov
  obtain ⟨s,φ,K,hs,hr⟩ := hq.2
  obtain ⟨t,ψ,L,ht,he⟩ := hb.2
  let U := packed A p k φ s
  let V := packed A p k ψ t
  have hu : (calculus A p S k).admissible U :=
    packed_test hA (fun n => inv_pos.mpr (zero_lt_one.trans_le (hk n))) hz hs
  have sub : (calculus A p S k).support U ⊆ (calculus A p S k).core V := by
    rw [← same_micro hr]
    exact (cover_core hcov).trans (transfer_germ he 1)
  have hc : IdentityCover A p S k U V :=
    finite_core hu (fun _ _ => or_iff_not_imp_left.mpr (fun hn => sub hn))
  have err := residual_to_smoothing d hk (prod φ s K hs ψ t L ht hc)
  have h1 := (ideal B _ hb hr).2
  have h2 := (ideal U _ hu he).1
  have eq : restricted Q B = restricted U V + ((Q - U) - after (Q-U) B) - after U (B-V) := by
    funext n
    apply ContinuousLinearMap.ext
    intro x
    simp only [restricted,after,Pi.sub_apply,Pi.add_apply,comp_apply,sub_apply,
      add_apply,id_apply,map_sub]
    abel
  rw [eq]
  exact smoothing_to_residual d hk (smoothing_sub
    (smoothing_add err (smoothing_sub hr h1)) h2)

theorem composition_criterion (hA : ZeroEstimate A) (d : Resolution S)
    (hk : ∀ n, 1 ≤ k n) (hz : Tendsto (scale k) atTop (𝓝 0)) :
    OrdinaryComposition A p S k ↔ TestComposition A p S k ∧ ResidualIdeal A p S k := by
  refine ⟨fun h => ⟨?_,ideal_of_ordinary hA d hk hz h⟩,fun h =>
    compose_on_tests hA d hk hz h.1 h.2⟩
  intro φ s K hs ψ t L ht hcov
  have hp (n) : 0 < scale k n := inv_pos.mpr (zero_lt_one.trans_le (hk n))
  have hu : (calculus A p S k).admissible (packed A p k φ s) := packed_test hA hp hz hs
  exact h _ _ hu (packed_test hA hp hz ht) (live_compact hu) hcov

#print axioms composition_criterion
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
