import Helmholtz.P1S4Quadratic
import Helmholtz.P1S4Separate

/-! Lemma 4.4, C. At least one whole family of backward
rays misses a ball of radius proportional to |t|+‖x-y‖.
Only velocities at the same output point enter this alternative. -/
noncomputable section
open Set Filter Topology Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Energy Helmholtz.P1S4Regular Helmholtz.P1S4Phase
namespace Helmholtz.P1S4Actual

def distance (x y : Plane) (t : ℝ) := |t| + ‖x-y‖

def Miss (a : Plane → ℝ) (b : Symbol) (ε : ℝ) (x y : Plane) (t : ℝ) :=
  ∀ ξ, b x ξ ≠ 0 → ∀ u, Trajectory a (x,ξ) u →
    ε * distance x y t ≤ ‖(u (-t)).1-y‖

variable {m n : Plane → ℝ} {χ : ℝ → ℝ} {b d : Symbol} {l R c : ℝ}
  {u D A ε J : ℝ} {x y : Plane} {t : ℝ}

theorem reaches {ξ : Plane} {w : ℝ → Pair} (ha : Controlled m R A)
    (hz : ‖ξ‖ ≤ R) (hw : Trajectory m (x,ξ) w)
    (h : ‖(w (-t)).1-y‖ < ε * distance x y t) :
    ‖x-y-t • ((2/m x) • ξ)‖ ≤ A*|t|^2 + ε * distance x y t := by
  rw [show x-y-t • ((2/m x) • ξ) = (x-t • ((2/m x) • ξ)-(w (-t)).1)+((w (-t)).1-y)
    by abel]
  exact (norm_add_le _ _).trans (add_le_add (ha (x,ξ) hz w hw t) h.le)

theorem excludes (h : Cutoffs b d χ l R c)
    (hu : 0 < u) (hm : m x ∈ Icc u D) (hn : n x ∈ Icc u D)
    (ha : Controlled m R A) (hb : Controlled n J A)
    (hj : ∀ x η, d x η ≠ 0 → ‖η‖ ≤ J)
    (hL : 0 < distance x y t) (ht₁ : A * |t| ≤ 1)
    (ht₂ : 4 * A * |t| ≤ (2*l/D)*c)
    (hs : 2 * ε ≤ 1) (he : 8 * (2+2*R/u) * ε < (2*l/D)*c) :
    Miss m b ε x y t ∨ Miss n d ε x y (-t) := by
  by_contra! H
  unfold Miss at H
  push Not at H
  obtain ⟨⟨ξ,hξ,w,hw,h₁⟩,η,hη,v,hv,h₂⟩ := H
  have hD := (hu.trans_le hm.1).trans_le hm.2
  have hl := h.lower
  have hc := h.angle
  have hg : 0 < (2*l/D)*c := by positivity
  obtain ⟨_,h₃,_,_⟩ := h.annuli x ξ η hξ hη
  obtain ⟨hp,hq⟩ := velocity_pair h hu hm hn hξ hη
  have h₅ := reaches ha h₃ hw h₁
  have h₆ := reaches hb (hj x η hη) hv h₂
  simp only [distance,abs_neg,neg_smul,sub_neg_eq_add] at h₆
  exact reach_incompatible hL hg hp hq ht₁ ht₂ hs he h₅ h₆

#print axioms reaches
#print axioms excludes
end Helmholtz.P1S4Actual
end
