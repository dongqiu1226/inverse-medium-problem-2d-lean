import InxNormal
import InxSlab

/-!
Paper 2320–2329 and 2377–2385. Reduce the off-axis invariance
assumption to ordinary outgoing propagation, pseudolocality and the
real dynamics. In particular a later high-horizontal visit cannot
occur even after leaving a source patch.
-/
noncomputable section
open Set

namespace Helmholtz.Instability.Strip
open Helmholtz.Instability.OffAxis

structure Point where
  x : ℝ
  y : ℝ
  ξ : ℝ
  η : ℝ

def characteristic (n : ℝ → ℝ → ℝ) (z : Point) := z.ξ^2+z.η^2 = n z.x z.y
def near (D : Set (ℝ × ℝ)) (z : Point) := (z.x,z.y) ∈ D

variable {n : ℝ → ℝ → ℝ}

def Ray.point (r : Ray n) (s : ℝ) : Point := ⟨r.X s,r.Y s,r.A s,r.B s⟩

def rayStep (n : ℝ → ℝ → ℝ) (w z : Point) : Prop :=
  ∃ r : Ray n, Leaves r ∧ ∃ s t : ℝ, s ≤ t ∧ w = r.point s ∧ z = r.point t

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

structure Wavefront (E : Type*) [AddCommGroup E] [Module ℂ E] where
  trace : E → Set Point
  zero : trace 0 = ∅
  plus : ∀ x y, trace (x+y) ⊆ trace x ∪ trace y
  scalar : ∀ a : ℂ, ∀ x, trace (a • x) ⊆ trace x

def cone (n : ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) (δ : ℝ)
    (Γ : Wavefront E) : Submodule ℂ E where
  carrier := {x | ∀ z ∈ Γ.trace x, near D z → characteristic n z ∧ |z.ξ| ≤ 1-δ}
  zero_mem' := by simp [Γ.zero]
  add_mem' := by
    intro x y hx hy z hz h
    rcases Γ.plus x y hz with h₁|h₂
    · exact hx z h₁ h
    · exact hy z h₂ h
  smul_mem' := by
    intro a x hx z hz h
    exact hx z (Γ.scalar a x hz) h

def Localizes (Γ : Wavefront E) (L : Submodule ℂ (Op E)) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ A ∈ L, ∀ x : E, ∀ z ∈ Γ.trace (A x), z ∈ Γ.trace x ∧ near D z

def Outgoing (n : ℝ → ℝ → ℝ) (Γ : Wavefront E) (K : Submodule ℂ E) (G : Op E) : Prop :=
  ∀ y ∈ K, ∀ z ∈ Γ.trace (G y),
    z ∈ Γ.trace y ∨ ∃ w ∈ Γ.trace y, characteristic n w ∧ rayStep n w z

variable {a b δ : ℝ} {D : Set (ℝ × ℝ)}
  {Γ : Wavefront E} {L : Submodule ℂ (Op E)} {K : Submodule ℂ E} {P G : Op E}

theorem off_axis_propagates (h : FreeOutside n) (hf : SmallForce n)
    (hz : HorizontalSlab n a b) (hd : δ < 1/8)
    (hD : ∀ z ∈ D, z.1 ∈ Ioo a b)
    (hl : Localizes Γ L D) (hout : Outgoing n Γ K G)
    (hK : ∀ A ∈ L, ∀ x ∈ cone n D δ Γ, A x ∈ K)
    (hG : ∀ y ∈ K, P (G y) = y) :
    Propagates L P G (cone n D δ Γ) := by
  intro A hA x hx
  have hy := hK A hA x hx
  refine ⟨?_,hG _ hy⟩
  intro z htrace hnear
  rcases hout _ hy z htrace with h₀|⟨w,hw,_,r,hr,s,t,hst,rfl,rfl⟩
  · exact hx _ (hl A hA x z h₀).1 hnear
  · obtain ⟨hw',hwD⟩ := hl A hA x _ hw
    exact ⟨r.shell t,stays_off_axis r h hf hr hz
      (hD _ hwD) (hD _ hnear) hst hd (hx _ hw' hwD).2⟩

theorem on_cutoff (hd : 0 < δ) (hu : δ < 1/8)
    (hD : ∀ z ∈ D, 1-δ/2 ≤ n z.1 z.2)
    {x : E} (hx : x ∈ cone n D δ Γ) {z : Point} (hz : z ∈ Γ.trace x)
    (hn : near D z) : Real.sqrt δ ≤ |z.η| :=
  separation hd hu (hx z hz hn).1 (hD _ hn) (hx z hz hn).2

theorem local_normal_form
    {S I Ω : Type*} [AddCommGroup S] [Module ℝ S]
    {p : Jets S I} {J : ℕ} {R : ℝ} {Z : ℤ → Op E} {M W Y H q : Op E}
    {T U : Action S} {Q : Family S →+ Op E} {hp : Chart p (Real.sqrt δ) R}
    (h : FreeOutside n) (hf : SmallForce n) (hz : HorizontalSlab n a b)
    (hd : 0 < δ) (hu : δ < 1/8) (hD : ∀ z ∈ D, z.1 ∈ Ioo a b)
    (hl : Localizes Γ L D) (hout : Outgoing n Γ K G)
    (hG : ∀ y ∈ K, P (G y) = y) (hg : ∀ y ∈ K, G (P y) = y)
    (law : LeftRules hp J L P M W Y H (cone n D δ Γ) T U Q)
    (phase : PhaseDifferentiation P Y M W Z) (hR : 0 ≤ R) (hJ : 3 ≤ J)
    (hZ : PhaseLaw Z q) (hm : ClosedProducts L) (hq : q ∈ L)
    (hloc : Localized L Z (cone n D δ Γ) K)
    {u : E} (hx : u ∈ cone n D δ Γ) (hcut : ∀ A ∈ L, A (P u) = 0)
    (O : E →ₗ[ℂ] Readout J Ω) (ho : ∀ y ∈ K, O (P y) = 0)
    {r d : ℕ} (hord : d < 2*r) (hodd : d%2=1) {f : Values Ω}
    (he : observe J Ω f = O (modulated Z q (((G*modulated Z q)^(d-1)) u))) :
    Flat J f := by
  have hk (A : Op E) (ha : A ∈ L) (x : E) (hx : x ∈ cone n D δ Γ) : A x ∈ K := by
    simpa only [hZ.1,one_mul] using hloc 0 A ha x hx
  have hprop := off_axis_propagates h hf hz hu hD hl hout hk hG
  exact normal_output law phase (Real.sqrt_pos.mpr hd) hR hJ hZ hm hq hloc hprop
    hx hcut hg O ho hord hodd he

#print axioms off_axis_propagates
#print axioms on_cutoff
#print axioms local_normal_form

end Helmholtz.Instability.Strip
end
