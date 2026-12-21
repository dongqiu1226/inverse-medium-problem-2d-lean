import WFA3Causal
import WFA3Resolve

/-! Lemma 4.7. Use the same common C¹ limit for both smoothed
media. Derive all phase partitions at compact endpoints from
the static calculus. Stone and pure spatial cutoff errors remain. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Nontrapping Helmholtz.P1Path Helmholtz.Interfaces
open Helmholtz.P1S4Reference Helmholtz.P1S4Budget Helmholtz.P1S4Actual
open Helmholtz.P1S4Moving Helmholtz.P1S4Profile Helmholtz.P1S4RawProp
open scoped SchwartzMap Real
namespace Helmholtz.WFA3

variable {B : Set Phase} {R l : ℝ}

def integralTerm (m n : ℝ → Plane → ℝ) (χ ϑ : ℝ → ℝ)
    (L J N : CutPair B R l) (ω : ℝ → ℝ) (h : ℝ)
    (x : Plane) (u : Sample) (q v : Plane → ℂ) :=
  weight ω h u * P1S4Integral.term (side (L.W m χ) h (-(u.2 0)) x)
    (side (N.W n χ) h (-(u.2 2)) x) (hub (J.W m ϑ) h (u.2 1)) q v

theorem resolved {m n : ℝ → Plane → ℝ} {χ ϑ : ℝ → ℝ} {L J N : CutPair B R l}
    {Φ : Flow} {T d h : ℝ}
    (D : Resolution L m χ Φ T d) (E : Resolution J m ϑ Φ T d)
    (F : Resolution N n χ Φ T d) (hh : 0 < h) (ω : ℝ → ℝ) (x : Plane)
    (u : Sample) (q v : Plane → ℂ) :
    integralTerm m n χ ϑ L J N ω h x u q v =
      product D.box E.box F.box h x u.2 (weight ω h u) q v := by
  have h₁ : side (L.W m χ) h (-(u.2 0)) x =
      (fun y => ∑ i, side (D.box i).leg.W h (-(u.2 0)) x y) :=
    funext fun y => D.side_eq hh _ x y
  have h₂ : hub (J.W m ϑ) h (u.2 1) =
      (fun y z => ∑ i, hub (E.box i).leg.W h (u.2 1) y z) :=
    funext fun y => funext fun z => E.hub_eq hh _ y z
  have h₃ : side (N.W n χ) h (-(u.2 2)) x =
      (fun y => ∑ i, side (F.box i).leg.W h (-(u.2 2)) x y) :=
    funext fun y => F.side_eq hh _ x y
  rw [integralTerm,product,h₁,h₂,h₃]

set_option maxHeartbeats 900000 in
theorem low_causal_actual (hc : Calculus) (a : Point → ℝ) (ha : ContDiff ℝ 1 a)
    {Z : Set Phase} (T : ℝ) (hT : 0 ≤ T) (hz : IsCompact Z) (hb : IsCompact B)
    (he : ∀ z ∈ Z, z.2 ≠ 0)
    {m n : ℝ → Plane → ℝ} (hm : Smoothing m) (hn : Smoothing n)
    (hu : LimitUniqueness m) (hv : LimitUniqueness n)
    (hu' : Approaches m a) (hv' : Approaches n a) {Ψ Ξ : ℝ → Flow}
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (hΞ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (n h) z (fun t => Ξ h t z))
    (θ β : 𝓢(Plane,ℂ)) (hk : HasCompactSupport (θ : Plane → ℂ))
    (hβ : ∀ y, 2 < ‖y‖ → β y = 0) (R l : ℝ) (hl : 0 < l) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → 8*π*ε < r →
      ∀ {χ ϑ : ℝ → ℝ}, Profile χ → Profile ϑ →
      ∀ (L J N : CutPair B R l) (z : Phase), z ∈ Z →
      near L.incoming z r → near N.incoming z r →
      ∀ (ω : ℝ → ℝ), Continuous ω → ∀ a₀ b₀ M : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ q v : Signal,
      let g := fun x u => integralTerm m n χ ϑ L J N ω h x u
        (first m θ β ε h q) (divided m n θ β ε h v)
      (∀ x, IntegrableOn (g x) (causal a₀ b₀ T)) ∧
      ∃ f : Signal, ⇑f =ᵐ[volume] (fun x => ∫ u in causal a₀ b₀ T, g x u) ∧
      ‖f‖ ≤ C*h^M*‖q‖*‖v‖ := by
  obtain ⟨Φ,hΦ,hadd,hrev,henergy,hclose,hclose'⟩ :=
    P1S4Reference.common ha hm hn hu hv hu' hv' hΨ hΞ
  let X : Medium m Φ := ⟨Ψ,hm,hu,hΨ,hclose⟩
  let Y : Medium n Φ := ⟨Ξ,hn,hv,hΞ,hclose'⟩
  obtain ⟨r,d,hr,hd,_,H⟩ := causal_product Φ a hΦ hadd hrev T hT hz hb
    (fun z hz => henergy z (he z hz)) hm hn θ β hk hβ R l hl
  refine ⟨r,hr,?_⟩
  intro ε he₀ hε χ ϑ hχ hϑ L J N z hZ hL hN ω hω a₀ b₀ M
  obtain ⟨D⟩ := resolve hc X hχ L hT hd
  obtain ⟨E⟩ := resolve hc X hϑ J hT hd
  obtain ⟨F⟩ := resolve hc Y hχ N hT hd
  obtain ⟨C,hC,hbound⟩ := H ε he₀ hε D.box E.box F.box z hZ (D.near_start hL)
    (F.near_start hN) ω hω a₀ b₀ M
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin] with h hB hh q v
  simp only [resolved D E F hh]
  exact hB q v

#print axioms resolved
#print axioms low_causal_actual
end Helmholtz.WFA3
end
