import P1S5DiagonalRay

/-!
Class C. Lemma 5.5, source/main.tex 1678–1682.
Joint continuity and the tube lemma confine all short rays to
the common collar. Both minimizing inequalities are used.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1400000
open Helmholtz.Simple.OpticalComparison (speed length travel gap Minimizing Allowed point Joint FlatDiagonal)
open Helmholtz.Simple
variable {b t : ℝ} {a d : Medium} {f : Plane → ℝ} {γ η : OpticalComparison.Rays}


theorem compact_column {A : (ℝ × ℝ) × ℝ → ℝ} {w : ℝ × ℝ}
    (hc : Continuous A) (hp : ∀ u ∈ Icc (0:ℝ) 1, 1 < A (w,u)) :
    ∀ᶠ z in 𝓝 w, ∀ u ∈ Icc (0:ℝ) 1, 1 ≤ A (z,u) := by
  have ho : IsOpen (A ⁻¹' Ioi 1) := isOpen_Ioi.preimage hc
  have hm : ({w} : Set (ℝ × ℝ)) ×ˢ Icc (0:ℝ) 1 ⊆ A ⁻¹' Ioi 1 := by
    rintro ⟨z,u⟩ ⟨hz,hu⟩
    change z = w at hz
    subst z
    exact hp u hu
  obtain ⟨V,U,hV,_,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho hm
  refine (show ∀ᶠ z in 𝓝 w, z ∈ V from hV.mem_nhds (h₁ (mem_singleton w))).mono ?_
  intro z hz u hu
  have h : 1 < A (z,u) := h₃ (show (z,u) ∈ V ×ˢ U from ⟨hz,h₂ hu⟩)
  exact h.le

theorem diagonal_collar (hb : 1 < b) (ha : Minimizing b a γ) (hj : Joint γ)
    {s r : ℝ} (he : point b s = point b r) :
    ∀ᶠ z in 𝓝 (s,r), ∀ u ∈ Icc (0:ℝ) 1, 1 ≤ ‖γ z.1 z.2 u‖ := by
  let A := fun p : (ℝ × ℝ) × ℝ => ‖γ p.1.1 p.1.2 (max 0 (min 1 p.2))‖
  have hp (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : 1 < A ((s,r),u) := by
    change 1 < ‖γ s r (max 0 (min 1 u))‖
    rw [min_eq_right hu.2,max_eq_right hu.1,diagonal_ray hb ha he hu,boundary_radius hb]
    exact hb
  refine (compact_column (A:=A) hj.1.norm hp).mono ?_
  intro z hz u hu
  have hh := hz u hu
  change 1 ≤ ‖γ z.1 z.2 (max 0 (min 1 u))‖ at hh
  rwa [min_eq_right hu.2,max_eq_right hu.1] at hh

theorem collar_le (ha : Minimizing b a γ) (hd : Minimizing b d η)
    (he : ∀ x, 1 ≤ ‖x‖ → d.n x = a.n x) {s r : ℝ}
    (h : ∀ u ∈ Icc (0:ℝ) 1, 1 ≤ ‖γ s r u‖) :
    travel d η s r ≤ travel a γ s r := by
  refine ((hd s r).2 _ (ha s r).1).trans_eq ?_
  unfold travel length
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  simp only [speed,he _ (h u hu)]

theorem collar_flat (hb : 1 < b) (ha : Minimizing b a γ) (hj : Joint γ)
    (hd : Minimizing b d η) (hk : Joint η) (he : ∀ x, 1 ≤ ‖x‖ → d.n x = a.n x) :
    FlatDiagonal b (gap d a η γ) := by
  intro s r h
  have hh := (diagonal_collar hb ha hj h).and (diagonal_collar hb hd hk h)
  rw [nhds_prod_eq] at hh
  obtain ⟨_,hs,_,hr,hz⟩ := eventually_prod_iff.mp hh
  filter_upwards [hs] with x hx
  filter_upwards [hr] with y hy
  obtain ⟨hx',hy'⟩ := hz hx hy
  exact sub_eq_zero.mpr (le_antisymm (collar_le ha hd he hx')
    (collar_le hd ha (fun v hv => (he v hv).symm) hy'))

#print axioms compact_column
#print axioms diagonal_collar
#print axioms collar_le
#print axioms collar_flat
end Helmholtz.Interfaces.RayForms
end
