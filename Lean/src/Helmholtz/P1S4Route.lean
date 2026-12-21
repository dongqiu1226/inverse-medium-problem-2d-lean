import Helmholtz.P1S4Sample
import Helmholtz.P1S4Box

/-! Lemma 4.7, C. A single filtered box contribution. The raw
kernels have spatial support, the Fourier masks have momentum
support. Each condition is used on the appropriate object. -/
noncomputable section
open Set MeasureTheory Helmholtz.Data Helmholtz.P1S4Mode Helmholtz.P1Path
open Helmholtz.P1S4Box Helmholtz.P1S4Frequency
namespace Helmholtz.P1S4Mask

structure Gate (h ρ d U G : ℝ) (p : Phase) (a : Func) : Prop where
  filtered : Filtered U a
  support : ∀ ξ, a ξ ≠ 0 → box h ρ p.2 ξ
  near : ∀ x y, G < ‖row a x y‖ → dist x y ≤ d

structure Side (Ω : Set Plane) (t d r U G : ℝ) (Φ : Flow) (p q : Phase) (f : Func) : Prop where
  data : Data Ω U f
  spatial : ∀ u, f u ≠ 0 → dist q.1 u ≤ d
  follows : ∀ u ∈ Ω, G < ‖f u‖ → dist (Φ t p) q ≤ r

structure Hub (Ω : Set Plane) (t d r U G : ℝ) (Φ : Flow) (p q : Phase)
    (H : Plane → Func) : Prop where
  data : Raw Ω U H
  spatial : ∀ u v, H u v ≠ 0 → dist p.1 u ≤ d ∧ dist q.1 v ≤ d
  follows : ∀ u ∈ Ω, ∀ v ∈ Ω, G < ‖H u v‖ → dist (Φ t p) q ≤ r

variable {Ω : Set Plane} {U G h ρ d r t : ℝ} {a b f : Func} {H : Plane → Func}
    {Φ : Flow} {p q : Phase}

theorem Side.large (hf : Side Ω t d r U G Φ p q f) (ha : Gate h ρ d U G q a)
    (hk : IsCompact Ω) (hu : 1 ≤ U) (ho : volume.real Ω ≤ U) (hg : 0 ≤ G)
    (z : Plane) (ht : U^4*G < ‖input a f z‖) :
    dist q.1 z ≤ 2*d ∧ dist (Φ t p) q ≤ r := by
  obtain ⟨u,hu',h₁,h₂⟩ := ha.filtered.sample hf.data hk hu ho hg z ht
  have hs := hf.spatial u (norm_pos_iff.mp (hg.trans_lt h₂))
  exact ⟨(dist_triangle _ u _).trans (by linarith only [hs,ha.near _ _ h₁]),
    hf.follows u hu' h₂⟩

theorem Hub.large (hH : Hub Ω t d r U G Φ p q H)
    (ha : Gate h ρ d U G p a) (hb : Gate h ρ d U G q b)
    (hk : IsCompact Ω) (hu : 1 ≤ U) (ho : volume.real Ω ≤ U) (hg : 0 ≤ G)
    (z y : Plane) (ht : U^4*G < ‖middle a b H z y‖) :
    dist p.1 z ≤ 2*d ∧ dist q.1 y ≤ 2*d ∧ dist (Φ t p) q ≤ r := by
  obtain ⟨u,hu',v,hv',h₁,h₂,h₃⟩ := hH.data.sample ha.filtered hb.filtered hk hu ho hg z y ht
  obtain ⟨hs,hs'⟩ := hH.spatial u v (norm_pos_iff.mp (hg.trans_lt h₃))
  have h₄ := ha.near _ _ h₁
  rw [dist_comm] at h₄
  exact ⟨(dist_triangle _ u _).trans (by linarith only [hs,h₄]),
    (dist_triangle _ v _).trans (by linarith only [hs',hb.near _ _ h₂]),
    hH.follows u hu' v hv' h₃⟩

def build {Z B : Set Phase} {T : ℝ} {z : Phase} {u : Times} {w : Ends} {c e g : Func}
    (hk : IsCompact Ω) (hu : 1 ≤ U) (ho : volume.real Ω ≤ U) (hg : 0 ≤ G)
    (hr : 4*d ≤ r) (hin : (z,u,w) ∈ trials Z B T)
    (h₀ : dist (w 0) z ≤ r) (h₄ : dist (w 4) z ≤ r)
    (ha : Gate h ρ d U G (w 1) a) (hb : Gate h ρ d U G (w 2) b)
    (he : Gate h ρ d U G (w 3) e) (hc : Gate h ρ d U G (w 5) c)
    (hf : Side Ω (-u 0) d r U G Φ (w 0) (w 1) f)
    (hH : Hub Ω (u 1) d r U G Φ (w 2) (w 3) H)
    (hg' : Side Ω (-u 2) d r U G Φ (w 4) (w 5) g)
    (A : ℂ) (hA : ‖A‖ ≤ U) :
    Piece Z B T Φ Ω r h ρ (U^5) (U^4*G) where
  z := z
  t := u
  w := w
  inside := hin
  L := input a f
  N := input c g
  K := middle b e H
  coefficient := A
  size := hA.trans (le_self_pow₀ hu (by decide : (5:ℕ) ≠ 0))
  kernels := kernel_bounds hu hk ho ha.filtered hb.filtered hc.filtered he.filtered
    hf.data hg'.data hH.data
  spectral := spectra hu hk ho ha.filtered hb.filtered hc.filtered he.filtered
    hf.data hg'.data hH.data ha.support hb.support he.support hc.support
  travel x _ y _ hl hm hn := by
    obtain ⟨h₁,h₁'⟩ := hf.large ha hk hu ho hg x hl
    obtain ⟨h₂,h₃,h₂'⟩ := hH.large hb he hk hu ho hg x y hm
    obtain ⟨h₅,h₃'⟩ := hg'.large hc hk hu ho hg y hn
    rw [dist_comm] at h₂ h₅
    exact ⟨h₀,h₄,(dist_triangle _ x _).trans (by linarith only [hr,h₁,h₂]),
      (dist_triangle _ y _).trans (by linarith only [hr,h₃,h₅]),h₁',h₂',h₃'⟩

#print axioms Side.large
#print axioms Hub.large
#print axioms build
end Helmholtz.P1S4Mask
end
