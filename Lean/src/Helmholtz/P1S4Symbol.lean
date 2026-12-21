import Helmholtz.P1S4Substitute
import Helmholtz.P1S4Window
import Helmholtz.P1ShortJoin

/-! Lemma 4.4, C. The entire symbol part of ShortGoal follows
from ordinary compact smooth cutoffs and coefficient smoothing.
The operator statement uses the explicit kernel estimates and
representations listed in the last theorem. -/
noncomputable section
open Set Filter Topology Helmholtz.Data Helmholtz.ShortSymbol
open Helmholtz.P1S4Regular Helmholtz.P1S4Joint
open Helmholtz.P1ShortJoin Helmholtz.Interfaces
namespace Helmholtz.P1S4Symbol

variable {m n : ℝ → Plane → ℝ} {b d : Symbol} {χ : ℝ → ℝ} {l R c : ℝ}

theorem regular (hm : Smoothing m) (hn : Smoothing n) (h : Cutoffs b d χ l R c) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), RegularLevel (m t) (n t) b d χ := by
  obtain ⟨_,w⟩ := h.window
  obtain ⟨_,M,hp,_,h₁⟩ := hm.1
  obtain ⟨_,N,hq,_,h₂⟩ := hn.1
  filter_upwards [h₁,h₂] with t h₃ h₄
  exact w.regular (D := max M N)
    (fun x => ⟨hp.trans_le (h₃.2 x).1,(h₃.2 x).2.trans (le_max_left _ _)⟩)
    (fun x => ⟨hq.trans_le (h₄.2 x).1,(h₄.2 x).2.trans (le_max_right _ _)⟩)

theorem momentum (hm : Smoothing m) (hn : Smoothing n) (h : Cutoffs b d χ l R c) :
    UniformDerivatives (fun t => principal (m t) (n t) b d χ) := by
  obtain ⟨_,w⟩ := h.window
  obtain ⟨K,hK,hzero⟩ := h.compact
  exact derivatives (F := atValues b d χ) hm hn hK
    (fun p hp => hzero (fun _ => p.1.1.1) (fun _ => p.1.1.2) _ _ hp)
    (fun p hp => smooth_values w h.radius h.bSmooth h.dSmooth h.χSmooth hp)

theorem goal (hm : Smoothing m) (hn : Smoothing n) (h : Cutoffs b d χ l R c)
    (TBC TBI : ℝ → Op) (Q : ℝ → Symbol → Op) (D u v u₀ v₀ : Term) (ω : ℝ → ℂ)
    (hD : rapid D) (hT : represented D TBC)
    (hr : rapid (fun t x y s => ω (t*s)*(u t x y s*v t x y s)))
    (hr' : rapid (fun t x y s => u₀ t x y s*v₀ t x y s))
    (hp : represented (fun t x y s =>
      ω (t*s)*(u t x y s*v t x y s)-u₀ t x y s*v₀ t x y s)
      (fun t => TBI t - Q t (principal (m t) (n t) b d χ)))
    {F B L : ℝ} (hf : 0 < F) (hb : 0 < B) (hl : 0 ≤ L)
    (hfields : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y s,
      ‖u t x y s‖ ≤ B ∧ ‖v t x y s‖ ≤ B ∧ ‖u₀ t x y s‖ ≤ B ∧
      ‖u t x y s-u₀ t x y s‖ ≤ F*t*(1+‖s‖)^2 ∧
      ‖v t x y s-v₀ t x y s‖ ≤ F*t*(1+‖s‖)^2)
    (hω : ∀ t > 0, ∀ s, ‖ω (t*s)-1‖ ≤ L*t*‖s‖) :
    ShortGoal m n b d χ TBC TBI Q := by
  obtain ⟨K,hK,hzero⟩ := h.compact
  exact ⟨regular hm hn h,momentum hm hn h,
    ⟨K,hK,Eventually.of_forall fun t => hzero (m t) (n t)⟩,
    short_input TBC TBI _ D u v u₀ v₀ ω hD hT hr hr' hp hf hb hl hfields hω⟩

#print axioms regular
#print axioms momentum
#print axioms goal
end Helmholtz.P1S4Symbol
end
