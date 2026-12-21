import HourCStaticZ

/-!
§4.2 [Z, Chapters 4 and 14]. Static left symbols after spatial
dilation. The classical rules on this page refer only to single
operators and binary or adjoint products. No flow, time mesh,
prescribed number of factors or positive-derivative gain is included.
-/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Global Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean Helmholtz.P1S4Test
open Helmholtz.P1S4Profile Helmholtz.P1S4Exterior Helmholtz.P1S4Evolution
open scoped InnerProduct ContDiff SchwartzMap
namespace Helmholtz.StaticConstruction.Standard

/-- Uniform ellipticity and order-zero bounds in the dilated variables.
There is no small factor in these estimates. -/
structure Elliptic (m : ℝ → Plane → ℝ) : Prop where
  bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ContDiff ℝ ∞ (m h) ∧ ∀ x, c ≤ m h x ∧ m h x ≤ C
  bounded : ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x,
    ‖iteratedFDeriv ℝ j (P1S4Local.zoom (m h) 0 (unit h)) x‖ ≤ C

theorem elliptic {m : ℝ → Plane → ℝ} (hm : UniformMetric m) : Elliptic m := by
  refine ⟨hm.bounds,?_⟩
  intro j hj
  obtain ⟨C,_,h⟩ := hm.derivatives j hj
  exact ⟨1,zero_lt_one,(h.and (unit_small (C:=C))).mono fun _ hh x =>
    (hh.1 x).trans hh.2⟩

abbrev Quantizer := ℝ → (Pair → ℂ) → Op
abbrev Collection := ℝ → Op → Set Pair → Prop

def Unital : Collection := fun _ X S => X = 1 ∧ S = univ

def Dual (A : Collection) : Collection :=
  fun h X S => ∃ Y, A h Y S ∧ X = Y†

def Compose (A B : Collection) : Collection :=
  fun h X S => ∃ Y Z U V, A h Y U ∧ B h Z V ∧ X = Y*Z ∧ S = U ∩ V

/-- A uniform finite-order expansion, with any requested finite
number of symbol seminorms controlled at each truncation order.
The localizing set may depend on the member and the scale. -/
def Expands (Q : Quantizer) (A : Collection) : Prop :=
  ∀ n N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ X S, A h X S → IsClosed S ∧ ∃ a : ℕ → Pair → ℂ,
      (∀ j < n, ContDiff ℝ ∞ (a j) ∧ Function.support (a j) ⊆ S ∧
        ∀ k ≤ N, ∀ z, ‖iteratedFDeriv ℝ k (a j ∘ scalePhase h) z‖ ≤ C) ∧
      ‖X - ∑ j ∈ Finset.range n, (P1S4Moving.gap h)^j • Q h (a j)‖ ≤
        C*P1S4Moving.gap h^n

variable {Q : Quantizer} {A B : Collection}

theorem Expands.restrict (ha : Expands Q A)
    (hb : ∀ h > 0, ∀ X S, B h X S → A h X S) : Expands Q B := by
  intro n N
  obtain ⟨C,hC,h⟩ := ha n N
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,h] with t ht hh X S hX
  exact hh X S (hb t ht X S hX)

theorem Expands.enlarge (ha : Expands Q A)
    (hb : ∀ h > 0, ∀ X S, B h X S → IsClosed S ∧ ∃ T ⊆ S, A h X T) : Expands Q B := by
  intro n N
  obtain ⟨C,hC,h⟩ := ha n N
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,h] with t ht hh X S hX
  obtain ⟨hs,T,hT,hf⟩ := hb t ht X S hX
  obtain ⟨_,f,hf',he⟩ := hh X T hf
  refine ⟨hs,f,?_,he⟩
  intro j hj
  obtain ⟨hd,hu,hk⟩ := hf' j hj
  exact ⟨hd,hu.trans hT,hk⟩

def Chart (a : Index → Pair → ℝ) (K : Set Index) (flip : Bool) : Collection :=
  fun h X S => ∃ y ∈ K,
    X = (if flip then (1:Op) - action h (a y) else action h (a y)) ∧
    S = tsupport (fun z => if flip then 1 - a y z else a y z)

/-- Ordinary left symbolic calculus with compact parameters, and
smooth spectral multipliers. The coefficient of an adjoint or binary
product is local in the germs of its operands. -/
structure Algebra (Q : Quantizer) : Prop where
  zero : ∀ h > 0, Q h 0 = 0
  one : Expands Q Unital
  chart : ∀ (a : Index → Pair → ℝ) (K : Set Index) (flip : Bool),
    IsCompact K → ContDiff ℝ ∞ (Function.uncurry a) →
    (∃ R, ∀ y ∈ K, Limited R (a y)) → Expands Q (Chart a K flip)
  cutoff : ∀ b B, Cutoff b B →
    Expands Q (fun h X S => X = B h ∧ S = tsupport (b h))
  spectral : ∀ m, Elliptic m → ∀ χ, Profile χ →
    Expands Q (fun h X S =>
      X = propagator (P1S4Resolvent.resolvent (m h) h) χ h 0 ∧
      S = {z | level (m h) z ∈ tsupport χ})
  smoothSpectral : ∀ m, Elliptic m → ∀ g : 𝓢(ℝ,ℂ),
    Expands Q (fun h X S =>
      X = smooth (P1S4Resolvent.resolvent (m h) h) g ∧ S = univ)
  adjoint : ∀ A, Expands Q A → Expands Q (Dual A)
  product : ∀ A B, Expands Q A → Expands Q B → Expands Q (Compose A B)

end Helmholtz.StaticConstruction.Standard
end
