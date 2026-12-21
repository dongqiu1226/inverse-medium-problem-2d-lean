import NextA1Plan
import NextA3Ready

/-!
The input diagonal and the output propagation use one and the same
reference centre. Intersect their permitted momentum widths and
coefficient radii before passing to a finite cover.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Set MeasureTheory Filter
open scoped Topology Real ContDiff
open Helmholtz.Concentration.Virial (flatOutside)
open Helmholtz.Data (Medium)

def requirement (ρ T c u : ℝ) : Arc.Requirement :=
  fun w d s ε => Late.Ready ρ T (c/2) (2*u) (gradCap c u) w d s ε

variable {S : Set Medium} {G : Set Arc.Coeff} {c u A ρ τ T : ℝ}
  {χ : ℝ → ℝ} {M N : ℕ} {μ : Measure Plane} [IsProbabilityMeasure μ]

theorem references (H : Arc.Cohort S G c u A) (hg : ∀ w ∈ G, Arc.Dynamics w)
    (hr : 2 ≤ ρ) (ht : 0 < τ) (T : ℝ) :
    ∀ w ∈ G, Nonempty (Arc.Reference ρ τ T (requirement ρ T c u) w) := by
  apply H.references hg hr ht
  intro w hw f d γ s hv hp
  obtain ⟨k,hk,hv'⟩ := hp
  have hf : flatOutside w ρ :=
    fun x hx => H.exterior w hw x (lt_trans (by linarith : 1 < ρ) hx)
  have hu := H.lower.trans_le H.upper
  exact Late.ready (hg w hw).1 (H.first w hw).cd (H.bounds hw) hf hk hv' hv
    (half_pos H.lower) (show 0 < 2*u by positivity) (grad_pos hu c)

variable (p : Arc.Plan S G μ c u ρ τ T (requirement ρ T c u) χ M N)

theorem ready_at (j : Fin M) :
    (p.z.item j).radius ≤ 1 ∧ Late.Ready ρ T (c/2) (2*u) (gradCap c u) (p.z.w j)
      (p.z.item j).d p.s (p.z.item j).radius := by
  have h : Late.Ready ρ T (c/2) (2*u) (gradCap c u) (p.z.w j)
      (p.z.item j).d (p.z.item j).size (p.z.item j).radius := (p.z.item j).extra
  exact ⟨(p.z.item j).unit,h.shrink (p.s_le j) le_rfl⟩

theorem pad_at (j : Fin M) : Late.Pad p.P (p.z.item j).d :=
  ⟨⟨p.φ,p.r,p.u,p.r_pos,p.r_le j,p.u_ge j,p.pad,p.input⟩,p.norm⟩

end Helmholtz.Nontrapping.ShellGain.Early
end
