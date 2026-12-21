import Helmholtz.P1S4Slice
import Helmholtz.P1S4Global
import Helmholtz.P1S4Selected
import Helmholtz.P1S4Route

/-! Lemmas 4.2 and 4.7, C. The finite propagation argument
supplies the raw side and middle kernels for the low-low term.
All three families use ordinary cutoff operators. No Fourier
or spatial localization is postulated for the final factors. -/
noncomputable section
open Set Filter Topology Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1Path
open Helmholtz.P1S4Mean Helmholtz.P1S4Reference Helmholtz.P1S4Mask
open scoped ComplexConjugate
namespace Helmholtz.P1S4RawProp

structure Leg (T d : ℝ) (Φ : Flow) (p q : Phase) (W : Family) where
  m : ℝ → Plane → ℝ
  Ψ : ℝ → Flow
  b : Kernel
  c : Kernel
  χ : ℝ → ℝ
  B : ℝ → Op
  D : ℝ → Op
  A : ℝ → ℝ → Op
  smooth : Smoothing m
  unique : LimitUniqueness m
  trajectory : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z)
  common : Close Ψ Φ
  pair : PairData T d p q b c B D A W
  charts : P1S4Global.Charts m Ψ b c χ (localized B D A) T d

def side (W : Family) (h t : ℝ) (x u : Plane) := conj (W h t (u,x))
def hub (W : Family) (h t : ℝ) (u v : Plane) := conj (W h t (v,u))

variable {T R l d r : ℝ} {Φ : Flow} {p q : Phase} {W : Family} {Ω : Set Plane}

theorem Leg.pointwise (H : Leg T d Φ p q W) (hT : 0 ≤ T) (hd : 0 < d) :
    PointRapid W (separatedAt H.m H.Ψ H.b H.c H.χ d) T :=
  H.pair.point_rapid (P1S4Global.rapid H.m H.smooth H.unique H.Ψ H.trajectory
    H.b H.c H.χ (localized H.B H.D H.A) hT hd H.charts)

theorem Leg.large (H : Leg T d Φ p q W) (hw : Window Φ R T l r d)
    (hT : 0 ≤ T) (hl : 0 < l) (hr : 0 < r)
    (hp : ‖p‖ ≤ R) (hp' : l ≤ ‖p.2‖) (N : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      ∀ z, D*h^N < ‖W h t z‖ → dist (Φ t p) q ≤ r := by
  obtain ⟨D,hD,h₁⟩ := H.pointwise hT hw.1 N
  refine ⟨D,hD,?_⟩
  filter_upwards [hw.separates H.common hT hl hr,H.pair.localB,H.pair.localD,h₁]
    with h h₂ h₃ h₄ h₅ t ht z hz
  by_contra! h'
  exact hz.not_ge (h₅ t ht (h₂ p q hp hp' t ht h' H.m H.b H.c H.χ h₄ h₃) z)

theorem Leg.raw (H : Leg T d Φ p q W) (hw : Window Φ R T l r d)
    (hT : 0 ≤ T) (hl : 0 < l) (hr : 0 < r)
    (hp : ‖p‖ ≤ R) (hp' : l ≤ ‖p.2‖)
    (hΩ : ∀ u, dist p.1 u ≤ d ∨ dist q.1 u ≤ d → u ∈ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ D : ℝ, 0 < D ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      ∀ U G : ℝ, C*(h^2)⁻¹ ≤ U → D*h^N ≤ G →
        (∀ x, Side Ω t d r U G Φ p q (side W h t x)) ∧
        Hub Ω t d r U G Φ p q (hub W h t) := by
  obtain ⟨C,_,hc,_,h₁⟩ := H.pair.polynomial
  refine ⟨C,hc,?_⟩
  intro N
  obtain ⟨D,hd,h₂⟩ := H.large hw hT hl hr hp hp' N
  refine ⟨D,hd,?_⟩
  filter_upwards [H.pair.actual,h₁,h₂] with h h₃ h₄ h₅ t ht U G hu hg
  obtain ⟨hb,_,hs⟩ := h₄ t ht
  have hm := (h₃ t ht).1
  constructor
  · intro x
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · exact (show Continuous (side W h t x) by unfold side; fun_prop).measurable
    · intro u hu'
      have he : W h t (u,x) = 0 := by
        by_contra hn
        exact hu' (hΩ u (.inr (hs u x hn).1))
      simp [side,he]
    · intro u
      simpa [side] using (hb (u,x)).trans hu
    · intro u hne
      exact (hs u x (by simpa [side] using hne)).1
    · intro u _ hhigh
      exact h₅ t ht (u,x) (hg.trans_lt (by simpa [side] using hhigh))
  · refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · exact (show Continuous (fun a : Plane × Plane => hub W h t a.1 a.2)
        by unfold hub; fun_prop).measurable
    · intro u v hnot
      have he : W h t (v,u) = 0 := by
        by_contra hn
        exact hnot ⟨hΩ u (.inl (hs v u hn).2),hΩ v (.inr (hs v u hn).1)⟩
      simp [hub,he]
    · intro u v
      simpa [hub] using (hb (v,u)).trans hu
    · intro u v hne
      exact (hs v u (by simpa [hub] using hne)).symm
    · intro u _ v _ hhigh
      exact h₅ t ht (v,u) (hg.trans_lt (by simpa [hub] using hhigh))

#print axioms Leg.pointwise
#print axioms Leg.large
#print axioms Leg.raw
end Helmholtz.P1S4RawProp
end
