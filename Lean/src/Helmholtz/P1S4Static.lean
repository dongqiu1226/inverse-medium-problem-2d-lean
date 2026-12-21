import Helmholtz.P1S4Cover
import Helmholtz.P1S4WaveCFC
import Helmholtz.P1S4Slice
import Helmholtz.P1S4Global
import Helmholtz.P1S4Propagation

/-! Lemma 4.2, C. Choose one spectral plateau and one bounded
clock agreeing with energy on that plateau. Both are chosen
before every localization, mesh and decay order. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Evolution
open Helmholtz.P1S4Profile Helmholtz.P1S4Calculus Helmholtz.P1Polygon
open Helmholtz.P1S4Mean Helmholtz.P1S4Propagate
open scoped InnerProduct SchwartzMap
namespace Helmholtz.P1S4Moving

structure Program (χ : ℝ → ℝ) where
  η : ℝ → ℝ
  q : 𝓢(ℝ,ℂ)
  g : 𝓢(ℝ,ℂ)
  clock : Clock χ q g
  larger : Profile η
  full : ∀ t ∈ tsupport χ, η t = 1
  active : ∀ r : ℝ, r⁻¹-1 ∈ tsupport η → q r = ((r⁻¹-1:ℝ):ℂ)

variable {χ : ℝ → ℝ}

theorem program (H : Profile χ) : Nonempty (Program χ) := by
  obtain ⟨η,G,he⟩ := H.enlarge
  obtain ⟨q,_,hq⟩ := G.clock
  obtain ⟨_,g,hg⟩ := H.clock
  refine ⟨⟨η,q,g,⟨H,hq.real,?_,hg.scaled⟩,G,he,hq.active⟩⟩
  intro r hr
  exact hq.active r (subset_tsupport η (show η (r⁻¹-1) ≠ 0 by rw [he _ hr]; norm_num))

namespace Program
variable (p : Program χ)

def Q (J : Op) := smooth J p.q
def L (J : Op) (h : ℝ) := propagator J p.η h 0

variable {j : ℕ} {beginAt endAt : Pair → Prop} {edge : Pair → Pair → Prop}
    {K : Set Pair} {B D J : Op} {t T d h C M : ℝ}

theorem build (hj : IsSelfAdjoint J) (hc : 1 ≤ C) (hh : 0 < h) (h1 : h ≤ 1)
    (ht : |t| ≤ T)
    (G : Cover j beginAt endAt edge K B (propagator J χ h 0 * D†)
      (p.Q J) (p.L J h) t T d h C M) :
    ∃ (F V : ℕ → Op) (P : Fin j → Op) (W : Op),
      B ∘L propagator J χ h t ∘L D† = W * F (mesh t d) ∧
      Nonempty (Frame beginAt endAt edge K t d h C (mass C T M) M F V P W) := by
  have hq := p.clock.self hj
  have hL := enlarged p.clock.data p.larger p.full J (D†) h
  have hcomm := commutes p.clock p.larger hj h (speed h t)
  refine ⟨_,_,_,_,?_,⟨G.frame hq hc hh h1 ht hL hcomm⟩⟩
  unfold Q
  rw [orbit_last p.clock hj]
  rfl

end Program
#print axioms program
#print axioms Program.build
end Helmholtz.P1S4Moving
end

/-! Lemma 4.2, C. From static localization to the uniform
separated estimate. No space-time operator estimate enters
the hypothesis. The construction of the static symbols is
a separate analytic obligation. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Evolution
open Helmholtz.P1S4Profile Helmholtz.P1S4Calculus Helmholtz.P1Polygon
open Helmholtz.P1S4Mean Helmholtz.P1S4Propagate Helmholtz.P1S4Global
open Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open scoped InnerProduct
namespace Helmholtz.P1S4Moving

def Static (m : ℝ → Plane → ℝ) (b c : Kernel) (B D : ℝ → Op)
    (χ : ℝ → ℝ) (T ε : ℝ) : Prop :=
  ∃ p : Program χ, ∀ σ a, Limit m σ a →
    ∃ K : Set Pair, IsCompact K ∧ ∀ ω : ℝ → ℝ, Monotone ω → ContinuousAt ω 0 → ω 0 = 0 →
    (∀ x ∈ K, ∀ y ∈ K, ‖Hamilton a x-Hamilton a y‖ ≤ ω ‖x-y‖) →
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ j : ℕ, ∀ N : ℕ, ∃ E : ℝ, 1 ≤ E ∧
      ∀ᶠ l in atTop, ∀ t, |t| ≤ T →
        let h := σ l
        let J := P1S4Resolvent.resolvent (m h) h
        Nonempty (Cover j (start m c χ r ε h) (goal b ε h)
          (retained (Hamilton a) ω C t d) K (B h) (propagator J χ h 0 * (D h)†)
          (p.Q J) (p.L J h) t T d h E N)

variable {m : ℝ → Plane → ℝ} {b c : Kernel} {B D : ℝ → Op}
    {χ : ℝ → ℝ} {T ε : ℝ}

theorem Static.charts (H : Static m b c B D χ T ε) (hm : Smoothing m)
    (Ψ : ℝ → ℝ → Pair → Pair) :
    Charts m Ψ b c χ (localized B D (operator m χ)) T ε := by
  obtain ⟨p,hs⟩ := H
  intro σ a hl
  obtain ⟨K,hK,h₁⟩ := hs σ a hl
  obtain ⟨A,ω,hA,ha,hw,ho,hz,hω⟩ := P1S4Jet.modulus hK (Hamilton a)
    (P1S4Jet.continuous hl.2.1 hl.2.2.1)
  obtain ⟨C,r,hC,hr,hd⟩ := h₁ ω hw ho hz hω
  refine ⟨K,ω,A,C,r,hK,hw,ho,hz,hA,hC,hr,ha,hω,?_⟩
  filter_upwards [hd] with d hd'
  obtain ⟨j,hj⟩ := hd'
  refine ⟨j,fun N => ?_⟩
  obtain ⟨E,hE,h₂⟩ := hj N
  refine ⟨E,mass E T N,zero_le_one.trans hE,mass_pos hE _ _,?_⟩
  have he : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ h ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (show (0:ℝ)<1 from zero_lt_one))] with h hh h₁
    exact ⟨hh,(show h < 1 from h₁).le⟩
  filter_upwards [h₂,hl.1.eventually he,hl.1.eventually (resolves hm)] with l h₃ h₄ h₅ t ht _
  obtain ⟨G⟩ := h₃ t ht
  exact p.build h₅.2 hE h₄.1 h₄.2 ht G

#print axioms Static.charts
end Helmholtz.P1S4Moving
end
