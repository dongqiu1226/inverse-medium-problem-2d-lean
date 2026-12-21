import HourCStaticClosure

noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal Helmholtz.P1S4TubeOps Helmholtz.P1S4Propagate
open Helmholtz.P1S4Global Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean Helmholtz.P1S4Test
open Helmholtz.P1S4Profile Helmholtz.P1S4Exterior
open scoped InnerProduct ContDiff
namespace Helmholtz.StaticConstruction

variable {m : ℝ → Plane → ℝ} {a : Plane → ℝ} {σ : ℕ → ℝ} {K : Set Pair}
    {u w : Kernel} {B D : ℝ → Op} {χ : ℝ → ℝ} {p : Program χ}
    {T ε d b R h E t s v : ℝ} {N i : ℕ} {U : Set ℝ}


/-!
A left product has continuous coefficient symbols supported in
the intersection of the closed supports. Even when several closed
supports touch, empty intersection of the nonzero sets suffices.
-/
def Thick (S T : Set Pair) :=
  ∀ V : Set Pair, IsOpen V → V.Nonempty → V ⊆ T →
    ∃ W : Set Pair, IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧ W ⊆ S

theorem thick_closure {S : Set Pair} (hs : IsOpen S ∨ IsClosed S) : Thick S (closure S) := by
  intro V hV hv hsub
  rcases hs with ho | hc
  · obtain ⟨x,hx⟩ := hv
    exact ⟨V ∩ S,hV.inter ho,(mem_closure_iff.mp (hsub hx)) V hV hx,
      inter_subset_left,inter_subset_right⟩
  rw [hc.closure_eq] at hsub
  exact ⟨V,hV,hv,Subset.rfl,hsub⟩

theorem Thick.inter {S S' T T' : Set Pair} (h : Thick S T) (k : Thick S' T') :
    Thick (S ∩ S') (T ∩ T') := by
  intro V ho hv hs
  obtain ⟨Y,hY,hy,hy',hs'⟩ := h V ho hv (hs.trans inter_subset_left)
  obtain ⟨Z,hZ,hz,hz',hZ'⟩ := k Y hY hy (hy'.trans (hs.trans inter_subset_right))
  exact ⟨Z,hZ,hz,hz'.trans hy',subset_inter (hz'.trans hs') hZ'⟩

theorem Thick.zero {S T : Set Pair} (h : Thick S T) (he : ∀ z, z ∉ S)
    {f : Pair → ℂ} (hc : Continuous f) (hf : Function.support f ⊆ T) : f = 0 := by
  funext z
  by_contra hz
  obtain ⟨_,_,⟨x,hx⟩,_,hs⟩ := h (Function.support f)
    (isOpen_ne_fun hc continuous_const) ⟨z,hz⟩ hf
  exact he x (hs hx)

theorem Family.test_continuous (A : Family) (θ : Param) (s : ℝ) : Continuous (A.test θ s) :=
  (A.test_smooth θ).continuous.comp (continuous_const.prodMk continuous_id)

theorem Acts.tame {X : Op} {S : Set Pair} {f : Letter} (hc : Continuous (m h))
    (hp : ∀ x, 0 < m h x) (hs : Acts m h f X S) : IsOpen S ∨ IsClosed S := by
  induction f generalizing X with
  | compact a ha _ =>
    rw [hs.2]
    exact Or.inl (isOpen_ne_fun ha.continuous continuous_const)
  | cutoff b B _ =>
    rw [hs.2]
    exact Or.inr (isClosed_tsupport _)
  | energy χ H =>
    rw [hs.2]
    have hE : Continuous (level (m h)) := (continuous_snd.norm.pow 2).div
      (hc.comp continuous_fst) (fun z => (hp z.1).ne')
    exact Or.inr ((isClosed_tsupport _).preimage hE)
  | clock _ _ =>
    rw [hs.2]
    exact Or.inr isClosed_univ
  | family A =>
    obtain ⟨θ,s,_,_,rfl⟩ := hs
    exact Or.inl (isOpen_ne_fun (A.test_continuous θ s) continuous_const)
  | derivative A =>
    obtain ⟨θ,s,_,_,rfl⟩ := hs
    exact Or.inr isClosed_univ
  | adj f ih =>
    obtain ⟨Y,hy,_⟩ := hs
    exact ih hy
  | diff A =>
    obtain ⟨θ,s,_,_,rfl⟩ := hs
    exact Or.inl (isOpen_ne_fun (A.test_continuous θ s) continuous_const)
  | fixedDiff a ha _ =>
    rw [hs.2]
    exact Or.inl (isOpen_ne_fun ha.continuous continuous_const)

inductive Footprint (m : ℝ → Plane → ℝ) (h : ℝ) : List Letter → Op → Set Pair → Prop where
  | single {f X S} (hf : Acts m h f X S) : Footprint m h [f] X (closure S)
  | split {p q X Y S T} (hx : Footprint m h p X S) (hy : Footprint m h q Y T) :
      Footprint m h (p ++ q) (X*Y) (S ∩ T)

theorem Product.footprint {X : Op} {S : Set Pair} {L : List Letter} (hc : Continuous (m h))
    (hp : ∀ x, 0 < m h x) (hs : Product m h L X S) :
    ∃ T, Footprint m h L X T ∧ Thick S T := by
  induction hs with
  | single hf => exact ⟨_,.single hf,thick_closure (hf.tame hc hp)⟩
  | split _ _ ih ik =>
    obtain ⟨_,hx,hx'⟩ := ih
    obtain ⟨_,hy,hy'⟩ := ik
    exact ⟨_,hx.split hy,hx'.inter hy'⟩

/-- Ordinary symbol expansion through a prescribed finite order.
The map Q is the left quantization on the resulting symbol class.
We use only Q(0)=0 and the support of each coefficient. -/
def WordExpansion : Prop :=
  ∀ m, UniformMetric m → ∀ L : List Letter, ∀ n : ℕ,
    ∀ᶠ C : ℝ in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ Q : (Pair → ℂ) → Op, Q 0 = 0 ∧
      ∀ X S, Footprint m h L X S → ∃ a : ℕ → Pair → ℂ,
      (∀ j < n, Continuous (a j) ∧ Function.support (a j) ⊆ S) ∧
      ‖X - ∑ j ∈ Finset.range n, (P1S4Moving.gap h)^j • Q (a j)‖ ≤ C*P1S4Moving.gap h^n

theorem WordExpansion.locality (g : WordExpansion) : Locality := by
  intro m hm L n
  obtain ⟨c,_,hc,_,ha⟩ := hm.bounds
  filter_upwards [g m hm L n] with C he
  filter_upwards [he,ha] with h hh h₁ X S hX hS
  obtain ⟨Q,hQ,hu⟩ := hh
  obtain ⟨T,hT,hthick⟩ := hX.footprint h₁.1.continuous (fun x => hc.trans_le (h₁.2 x).1)
  obtain ⟨f,hf,h₂⟩ := hu X T hT
  have hz : ∑ j ∈ Finset.range n, (P1S4Moving.gap h)^j • Q (f j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨hk,hs⟩ := hf j (Finset.mem_range.mp hj)
    rw [hthick.zero hS hk hs,hQ,smul_zero]
  rwa [hz,sub_zero] at h₂

#print axioms Product.footprint
#print axioms WordExpansion.locality
end Helmholtz.StaticConstruction
end
