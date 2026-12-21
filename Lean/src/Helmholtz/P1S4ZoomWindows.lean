import Helmholtz.P1S4Tracking
import Helmholtz.P1S4Spatial

/-! Lemma 4.4, C. Work with the adjoint. The initial symbol
is the Fourier filter around the scaled observation point.
The final symbol is the spatial cutoff around the origin. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual
namespace Helmholtz.P1S4Local

variable {R D κ : ℝ} {b : Symbol}

def initial (p : Site R D) (b : Symbol) (κ : ℝ) (z : Pair) : ℂ :=
  ↑(cutoff p.center κ z.1 * b p.x z.2)

def final (κ : ℝ) (z : Pair) : ℂ := ↑(cutoff 0 κ z.1)

theorem active_near {f : Pair → ℂ} {z : Pair} (h : ∃ q ∈ tsupport f, dist z q < κ) :
    ∃ q, f q ≠ 0 ∧ dist z q < κ := by
  obtain ⟨q,hq,hd⟩ := h
  obtain ⟨w,hw,h₁⟩ := Metric.mem_closure_iff.mp hq (κ-dist z q) (sub_pos.mpr hd)
  exact ⟨w,hw,(dist_triangle z q w).trans_lt (by linarith)⟩

theorem initial_near (hk : 0 < κ) {p : Site R D} {z : Pair}
    (h : ∃ q ∈ tsupport (initial p b κ), dist z q < κ) :
    ∃ ξ, b p.x ξ ≠ 0 ∧ dist z (p.center,ξ) ≤ 3*κ := by
  obtain ⟨q,hq,hd⟩ := active_near h
  have h₁ : cutoff p.center κ q.1 * b p.x q.2 ≠ 0 := by
    intro he
    exact hq (by rw [initial,he,Complex.ofReal_zero])
  have h₂ : dist q.1 p.center < 2*κ :=
    lt_of_not_ge (fun he => left_ne_zero_of_mul h₁ (cutoff_zero hk he))
  refine ⟨q.2,right_ne_zero_of_mul h₁,?_⟩
  rw [Prod.dist_eq,max_lt_iff] at hd
  rw [Prod.dist_eq]
  exact max_le ((dist_triangle z.1 q.1 p.center).trans (by linarith [hd.1])) (by linarith [hd.2])

theorem final_near (hk : 0 < κ) {w : Pair}
    (h : ∃ q ∈ tsupport (final κ), dist w q < κ) : ‖w.1‖ ≤ 3*κ := by
  obtain ⟨q,hq,hd⟩ := active_near h
  have h₁ : dist q.1 0 < 2*κ := by
    by_contra! he
    exact hq (by rw [final,cutoff_zero hk he,Complex.ofReal_zero])
  rw [Prod.dist_eq,max_lt_iff] at hd
  rw [← dist_zero_right]
  exact (dist_triangle w.1 q.1 0).trans (by linarith [hd.1])

theorem active_bound (hb : Pure b) :
    ∃ B : ℝ, 0 < B ∧ ∀ p : Site R D, ∀ ξ, b p.x ξ ≠ 0 → ‖(p.center,ξ)‖ ≤ B := by
  obtain ⟨B,hB⟩ := (hb.compact.isCompact.image continuous_snd).isBounded.subset_ball (0:Plane)
  refine ⟨max 1 B,by positivity,?_⟩
  intro p ξ hξ
  have ht := hB ⟨(p.x,ξ),subset_tsupport _ hξ,rfl⟩
  rw [mem_ball,dist_zero_right] at ht
  rw [Prod.norm_def]
  exact max_le_max p.center_norm ht.le

#print axioms active_near
#print axioms initial_near
#print axioms final_near
#print axioms active_bound
end Helmholtz.P1S4Local
end
