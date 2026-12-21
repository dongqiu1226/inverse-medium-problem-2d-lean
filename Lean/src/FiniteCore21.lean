import GraphWeights21

/-! Pass from core germs, each of which may use its own representative,
to finitely many open sets with a common threshold in the sequence. -/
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

def IdentityCover (A : Op ℂ LocalOp) (p : Transfer ν M a D f)
    (S : SphereChart (Waves ν)) (k : ℕ → ℝ) (Q B : Family (Waves ν)) :=
  ∃ (r : ℕ) (s : Fin r → Sym) (V : Fin r → Set PhasePt),
    (∀ i, Represents A p S k B (s i) ∧ IsOpen (V i)) ∧
    (calculus A p S k).support Q ⊆ ⋃ i, V i ∧
    ∀ᶠ n in atTop, ∀ i, ∀ y ∈ V i, valueAt (s i) n y = 1

theorem finite_core (hq : (calculus A p S k).admissible Q)
    (h : ∀ x ∈ phaseOpen M D, x ∈ Germ A p S k Q 0 ∨ x ∈ Germ A p S k B 1) :
    IdentityCover A p S k Q B := by
  classical
  let K := (calculus A p S k).support Q
  have localize (x : K) : ∃ s V, Represents A p S k B s ∧ IsOpen V ∧ x.val ∈ V ∧
      ∀ᶠ n in atTop, ∀ y ∈ V, valueAt s n y = 1 := by
    obtain ⟨s,hs,V,hV,hx,hz⟩ := (h x.val (confined A p S k Q hq x.property)).resolve_left x.property
    exact ⟨s,V,hs,hV,hx,hz⟩
  choose s V hs ho hx hz using localize
  have cov : K ⊆ ⋃ x, V x := fun x h' => mem_iUnion.mpr ⟨⟨x,h'⟩,hx _⟩
  obtain ⟨L,hL⟩ := (live_compact hq).elim_finite_subcover V ho cov
  let e := (Fintype.equivFin (↥L)).symm
  let z := fun i => (e i).val
  refine ⟨_,fun i => s (z i),fun i => V (z i),fun i => ⟨hs _,ho _⟩,?_,?_⟩
  · intro x h'
    obtain ⟨y,hy,hm⟩ := mem_iUnion₂.mp (hL h')
    obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
    refine mem_iUnion.mpr ⟨i,?_⟩
    simpa only [z,hi] using hm
  exact eventually_all.mpr (fun i => hz (z i))

#print axioms finite_core
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
