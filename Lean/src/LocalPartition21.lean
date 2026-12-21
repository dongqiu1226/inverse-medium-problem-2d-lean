import CompositionTests21

/-! A compact test is a finite sum of tests subordinated to any
open cover of its support. We state the result as an induction
principle for additive estimates, preserving the original support. -/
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


def SmoothTest (q : Slice ℂ) := ContDiff ℝ ∞ q ∧ HasCompactSupport q

theorem split_test {q : Slice ℂ} (hs : SmoothTest q) {U V : Set PhasePt}
    (hu : IsOpen U) (hv : IsOpen V) (hc : tsupport q ⊆ U ∪ V) :
    ∃ a b : Slice ℂ, SmoothTest a ∧ SmoothTest b ∧ q = a+b ∧
      tsupport a ⊆ tsupport q ∩ U ∧ tsupport b ⊆ tsupport q ∩ V := by
  have hK : IsCompact (tsupport q ∩ Vᶜ) := hs.2.isCompact.inter_right hv.isClosed_compl
  obtain ⟨χ,hχ,_,hU,he⟩ := plateau hK hu
    (fun x hx => (hc hx.1).resolve_right hx.2)
  let a : Slice ℂ := fun x => q x * χ x
  let b : Slice ℂ := fun x => q x * (1-χ x)
  have ha : tsupport a ⊆ tsupport q := tsupport_mul_subset_left
  have hb : tsupport b ⊆ tsupport q := tsupport_mul_subset_left
  refine ⟨a,b,⟨hs.1.mul hχ,hs.2.isCompact.of_isClosed_subset (isClosed_tsupport _) ha⟩,
    ⟨hs.1.mul (contDiff_const.sub hχ),hs.2.isCompact.of_isClosed_subset
      (isClosed_tsupport _) hb⟩,?_,subset_inter ha (tsupport_mul_subset_right.trans hU),
    subset_inter hb ?_⟩
  · funext x
    simp only [a,b,Pi.add_apply]
    ring
  intro x hx
  by_contra hn
  have hz : ∀ᶠ y in 𝓝 x, b y = 0 := (he x ⟨hb hx,hn⟩).mono
    (fun y hy => by simp [b,hy])
  obtain ⟨W,hw,ho,hx'⟩ := mem_nhds_iff.mp hz
  obtain ⟨y,hy,hb'⟩ := mem_closure_iff.mp hx W ho hx'
  exact hb' (hw hy)

theorem test_induction {q : Slice ℂ} (hs : SmoothTest q) (P : Slice ℂ → Prop)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (near : ∀ x ∈ tsupport q, ∃ U : Set PhasePt, IsOpen U ∧ x ∈ U ∧
      ∀ a, SmoothTest a → tsupport a ⊆ tsupport q ∩ U → P a) : P q := by
  let Good := fun L : Set PhasePt => ∃ U : Set PhasePt, IsOpen U ∧ L ⊆ U ∧
    ∀ a, SmoothTest a → tsupport a ⊆ tsupport q ∩ U → P a
  have good : Good (tsupport q) := by
    refine hs.2.isCompact.induction_on (p:=Good) ?_ ?_ ?_ ?_
    · refine ⟨∅,isOpen_empty,Subset.rfl,?_⟩
      intro a _ ha
      have eq : a = 0 := by
        funext x
        exact image_eq_zero_of_notMem_tsupport (fun h => (ha h).2)
      rwa [eq]
    · rintro L T h ⟨U,ho,ht,hp⟩
      exact ⟨U,ho,h.trans ht,hp⟩
    · rintro L T ⟨U,hu,hl,hp⟩ ⟨V,hv,ht,hr⟩
      refine ⟨U ∪ V,hu.union hv,union_subset_union hl ht,?_⟩
      intro a ha hc
      obtain ⟨b,c,hb,hd,eq,hb',hd'⟩ := split_test ha hu hv (hc.trans inter_subset_right)
      rw [eq]
      exact add b c (hp b hb (fun _ h => ⟨(hc (hb' h).1).1,(hb' h).2⟩))
        (hr c hd (fun _ h => ⟨(hc (hd' h).1).1,(hd' h).2⟩))
    intro x hx
    obtain ⟨U,ho,hu,hp⟩ := near x hx
    exact ⟨U,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu),U,ho,Subset.rfl,hp⟩
  obtain ⟨U,_,hu,hp⟩ := good
  exact hp q hs (subset_inter Subset.rfl hu)

#print axioms test_induction
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
