import Helmholtz.P1S4RawProp
import Helmholtz.P1S4Ready

/-! Lemma 4.7, C. Physical formula for a single box configuration
with two spectral kernels and an adjoint causal propagator. Geometric
and Fourier tests are deduced at the level of this formula. -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.Data Helmholtz.P1Path
open Helmholtz.P1S4Reference Helmholtz.P1S4Mask Helmholtz.P1S4Box
open scoped SchwartzMap
namespace Helmholtz.P1S4RawProp

structure Config (Z B : Set Phase) (Ω : Set Plane) (Φ : Flow)
    (T R l d r ρ : ℝ) where
  z : Phase
  w : Ends
  active : z ∈ Z
  compact : ∀ j, w j ∈ B
  momentum : ∀ j, l ≤ ‖(w j).2‖
  radius : ∀ j, ‖w j‖ ≤ R
  support : ∀ j u, dist (w j).1 u ≤ d → u ∈ Ω
  output₁ : dist (w 0) z ≤ r
  output₂ : dist (w 4) z ≤ r
  W : Fin 3 → Family
  first : Leg T d Φ (w 0) (w 1) (W 0)
  second : Leg T d Φ (w 2) (w 3) (W 1)
  third : Leg T d Φ (w 4) (w 5) (W 2)
  a : 𝓢(Plane,ℂ)
  b : 𝓢(Plane,ℂ)
  c : 𝓢(Plane,ℂ)
  e : 𝓢(Plane,ℂ)
  ha : ∀ ξ, a ξ ≠ 0 → ‖(w 1).2-ξ‖ ≤ ρ
  hb : ∀ ξ, b ξ ≠ 0 → ‖(w 2).2-ξ‖ ≤ ρ
  hc : ∀ ξ, c ξ ≠ 0 → ‖(w 5).2-ξ‖ ≤ ρ
  he : ∀ ξ, e ξ ≠ 0 → ‖(w 3).2-ξ‖ ≤ ρ

variable {Z B : Set Phase} {Ω : Set Plane} {Φ : Flow} {T R l d r ρ : ℝ}

def Config.value (K : Config Z B Ω Φ T R l d r ρ) (h : ℝ) (x : Plane)
    (t : Times) (A : ℂ) (q v : Func) : ℂ :=
  A * P1S4Integral.term
    (input (mask K.a h) (side (K.W 0) h (-t 0) x))
    (input (mask K.c h) (side (K.W 2) h (-t 2) x))
    (middle (mask K.b h) (mask K.e h) (hub (K.W 1) h (t 1))) q v

def Config.Adapted (K : Config Z B Ω Φ T R l d r ρ) (h U G : ℝ) : Prop :=
  ∀ (x : Plane) (t : Times), (∀ i, |t i| ≤ T) → ∀ A : ℂ, ‖A‖ ≤ U →
    1 ≤ U → volume.real Ω ≤ U → 0 ≤ G →
    ∃ F : Piece Z B T Φ Ω r h ρ (U^5) (U^4*G), ∀ q v, K.value h x t A q v = F.value q v

theorem Config.localize (K : Config Z B Ω Φ T R l d r ρ)
    (hw : Window Φ R T l r d) (hT : 0 ≤ T) (hl : 0 < l) (hr : 0 < r)
    (hk : IsCompact Ω) :
    Ready K.Adapted := by
  have h₁ : Ready (fun h U G => ∀ t, |t| ≤ T → ∀ x,
      Side Ω t d r U G Φ (K.w 0) (K.w 1) (side (K.W 0) h t x)) := by
    obtain ⟨C,hC,H⟩ := K.first.raw hw hT hl hr (K.radius 0) (K.momentum 0)
      (Ω:=Ω) (fun u h => h.elim (K.support 0 u) (K.support 1 u))
    refine ⟨C,hC,?_⟩
    intro N
    obtain ⟨D,hD,h₁⟩ := H N
    exact ⟨D,hD,h₁.mono fun _ hx U G hu hg t ht => (hx t ht U G hu hg).1⟩
  have h₂ : Ready (fun h U G => ∀ t, |t| ≤ T →
      Hub Ω t d r U G Φ (K.w 2) (K.w 3) (hub (K.W 1) h t)) := by
    obtain ⟨C,hC,H⟩ := K.second.raw hw hT hl hr (K.radius 2) (K.momentum 2)
      (Ω:=Ω) (fun u h => h.elim (K.support 2 u) (K.support 3 u))
    refine ⟨C,hC,?_⟩
    intro N
    obtain ⟨D,hD,h₂⟩ := H N
    exact ⟨D,hD,h₂.mono fun _ hx U G hu hg t ht => (hx t ht U G hu hg).2⟩
  have h₃ : Ready (fun h U G => ∀ t, |t| ≤ T → ∀ x,
      Side Ω t d r U G Φ (K.w 4) (K.w 5) (side (K.W 2) h t x)) := by
    obtain ⟨C,hC,H⟩ := K.third.raw hw hT hl hr (K.radius 4) (K.momentum 4)
      (Ω:=Ω) (fun u h => h.elim (K.support 4 u) (K.support 5 u))
    refine ⟨C,hC,?_⟩
    intro N
    obtain ⟨D,hD,h₃⟩ := H N
    exact ⟨D,hD,h₃.mono fun _ hx U G hu hg t ht => (hx t ht U G hu hg).1⟩
  have masks := (cutoff K.a hw.1 K.ha).and ((cutoff K.b hw.1 K.hb).and
    ((cutoff K.e hw.1 K.he).and (cutoff K.c hw.1 K.hc)))
  refine (masks.and (h₁.and (h₂.and h₃))).mono ?_
  rintro h U G ⟨⟨ha,hb,he,hc⟩,h₄,h₅,h₆⟩ x t ht A hA hu ho hg
  have hin : (K.z,t,K.w) ∈ trials Z B T :=
    ⟨K.active,fun i _ => abs_le.mp (ht i),fun i _ => K.compact i⟩
  have hrd : 4*d ≤ r := by linarith only [hw.1,hw.2.2.2.1]
  refine ⟨P1S4Mask.build hk hu ho hg hrd hin K.output₁ K.output₂ ha hb he hc
    (h₄ _ (by rw [abs_neg]; exact ht 0) x) (h₅ _ (ht 1))
    (h₆ _ (by rw [abs_neg]; exact ht 2) x) A hA,?_⟩
  exact fun _ _ => rfl

#print axioms Config.localize
end Helmholtz.P1S4RawProp
end
