import FinishB4Density

/-! Pass from the classical openness statement at a single simple
metric to a perturbation class satisfying the *closure* condition.
The candidate limiting function is proved positive and Euclidean
outside the disk before it is bundled as a medium. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Smoothing
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S5Prior
open Helmholtz.Simple.Upper.Incoming.Boundary (uniform_open)
open Set Filter MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 2500000

variable {S U : Set Medium} {f : Plane → ℝ} {x : Plane} {u : ℕ → Medium}

theorem exterior_limit (h : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, Close 2 η (u i).n f)
    (hx : 1 ≤ ‖x‖) : f x = 1 := by
  by_contra hn
  have hp : 0 < ‖(1:ℝ)-f x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))
  obtain ⟨i,hi⟩ := (h _ hp).exists
  have he := hi.point x
  rw [(u i).exterior x hx] at he
  exact lt_irrefl _ he

def LimitSimple (U : Set Medium) :=
  ∀ (u : ℕ → Medium) (f : Plane → ℝ), (∀ i, u i ∈ U) → ContDiff ℝ 2 f →
    (∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, Close 2 η (u i).n f) →
    ∃ n : Medium, n.n = f ∧ SimpleDisc n 1

theorem neighborhood (op : OpenDisks) (hs : SimpleFamily S) :
    ∃ d : ℝ, 0 < d ∧ ∀ U : Set Medium,
      (∀ m ∈ U, ∃ n ∈ S, Close 2 d m.n n.n) → LimitSimple U := by
  rcases S.eq_empty_or_nonempty with hem|hne
  · refine ⟨1,one_pos,?_⟩
    intro U hu u f hv
    obtain ⟨n,hn,_⟩ := hu _ (hv 0)
    simp [hem] at hn
  obtain ⟨c,hc,_,hp⟩ := uniform_positive hs hne
  obtain ⟨δ,hδ,hd⟩ := uniform_open op hs (fun a => (media_spec hs a).2.1)
  let d := min c δ / 2
  have hpos : 0 < d := half_pos (lt_min hc hδ)
  have h₁ : d+d ≤ c := by unfold d; rw [add_halves]; exact min_le_left _ _
  have h₂ : d+d ≤ δ := by unfold d; rw [add_halves]; exact min_le_right _ _
  refine ⟨d,hpos,?_⟩
  intro U hu u f hv hf ht
  obtain ⟨i,hi⟩ := (ht d hpos).exists
  obtain ⟨n,hn,hclose⟩ := hu _ (hv i)
  have hdist := hi.symm.trans hclose
  have hpositive : ∀ y, 0 < f y := by
    intro y
    have hl : c ≤ n.n y := by
      obtain ⟨a,rfl⟩ := covers hs hn
      exact hp a y
    have hh := hdist.point y
    rw [Real.norm_eq_abs] at hh
    linarith [(abs_lt.mp hh).1]
  obtain ⟨m,hm⟩ := realize_medium hf.continuous hpositive (fun y hy => exterior_limit ht hy)
  refine ⟨m,hm,hd n hn m ?_ ?_⟩
  · rw [hm]; exact hf
  rw [hm]
  exact hdist.mono le_rfl h₂

theorem simple_subset (h : SimpleFamily S) (hu : U ⊆ S) : SimpleFamily U := by
  obtain ⟨l,β,B,hb,hv,hm,hB,hS⟩ := h.1
  exact ⟨⟨l,β,B,hb,hv,hm,hB,fun n hn => hS n (hu hn)⟩,
    fun u f hv => h.2 u f (fun i => hu (hv i))⟩

#print axioms neighborhood
end Helmholtz.Simple.Diff.Smoothing
end
