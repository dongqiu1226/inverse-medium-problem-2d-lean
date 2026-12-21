import Helmholtz.P1S4MaskData

/-! Lemma 4.7, C. Fix the auxiliary masks by the physical
momentum centers. The plateau is larger than the symbol support
and the support radius is exactly twice the box radius. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Data Helmholtz.ShortSymbol Helmholtz.P1Path
open scoped Real SchwartzMap ComplexConjugate
namespace Helmholtz.P1S4Actual

variable {d : ℝ} {p : Phase}

def auxiliary (hd : 0 < d) (p : Phase) : ContDiffBump p.2 :=
  ⟨3*d/2,2*d,by positivity,by linarith⟩

def screen (hd : 0 < d) (p : Phase) : 𝓢(Plane,ℂ) :=
  let ψ := auxiliary hd p
  let h : HasCompactSupport (Complex.ofRealCLM ∘ (ψ : Plane → ℝ)) :=
    ψ.hasCompactSupport.comp_left rfl
  h.toSchwartzMap (Complex.ofRealCLM.contDiff.comp ψ.contDiff)

theorem screen_real (hd : 0 < d) (p : Phase) (ξ : Plane) :
    conj (screen hd p ξ) = screen hd p ξ := Complex.conj_ofReal _

theorem screen_support (hd : 0 < d) (p : Phase) (ξ : Plane) (hξ : screen hd p ξ ≠ 0) :
    ‖p.2-ξ‖ ≤ 2*d := by
  rw [← dist_eq_norm,dist_comm]
  by_contra! he
  exact hξ (congrArg Complex.ofReal ((auxiliary hd p).zero_of_le_dist he.le)
    |>.trans Complex.ofReal_zero)

theorem near.plateau {b : Symbol} (hb : near b p d) (hd : 0 < d) :
    Plateau b (screen hd p) (d/(4*π)) := by
  intro u ξ ζ hu hζ
  have h := hb (u,ξ) (subset_tsupport (Function.uncurry b) hu)
  rw [Prod.dist_eq] at h
  have hx : dist ξ p.2 ≤ d := (le_max_right _ _).trans h
  have hy : ‖ζ-ξ‖ ≤ d/2 := hζ.trans_eq (by field_simp; norm_num)
  have hz : ζ ∈ closedBall p.2 (3*d/2) := by
    rw [mem_closedBall]
    rw [← dist_eq_norm] at hy
    exact (dist_triangle ζ ξ p.2).trans (by linarith)
  exact (congrArg Complex.ofReal ((auxiliary hd p).one_of_mem_closedBall hz)).trans
    Complex.ofReal_one

#print axioms screen_real
#print axioms screen_support
#print axioms near.plateau
end Helmholtz.P1S4Actual
end
