import NextA1Ready
import NextA1Chain

/-! Choose a common tube for the two three-ray estimates and the
short-input uniqueness argument. The coefficient radius and the diameter
of each output patch can be decreased independently. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set MeasureTheory Filter
open scoped Real Topology
open Helmholtz.Data (Medium)
open Helmholtz.Concentration.Virial (flatOutside)
open Helmholtz.P1S4Actual (near)

def strongRequirement (T c u : ℝ) : Arc.Requirement :=
  fun w d s ε => Early.requirement 2 T c u w d s ε ∧
    Early.ChainReady w Arc.seedSet T ε ∧ s ≤ ε

variable {S : Set Medium} {G : Set Arc.Coeff} {c u A τ T : ℝ}
    {χ : ℝ → ℝ} {M N : ℕ} {μ : Measure Plane} [IsProbabilityMeasure μ]

theorem strong_references (H : Arc.Cohort S G c u A)
    (hg : ∀ w ∈ G, Arc.Dynamics w) (ht : 0 < τ) (T : ℝ) :
    ∀ w ∈ G, Nonempty (Arc.Reference 2 τ T (strongRequirement T c u) w) := by
  apply H.references hg le_rfl ht
  intro w hw f d γ s hv hp
  obtain ⟨k,hk,hv'⟩ := hp
  have hf : flatOutside w 2 :=
    fun x hx => H.exterior w hw x (lt_trans (by norm_num : (1:ℝ) < 2) hx)
  have hu := H.lower.trans_le H.upper
  have hpos : ∀ x, 0 < w x := fun x => H.lower.trans_le (H.floor w hw x)
  have hbox : ∀ x, w x ∈ Icc c u := fun x =>
    ⟨H.floor w hw x,(le_abs_self _).trans ((H.first w hw).bound x)⟩
  obtain ⟨r,hr,hR⟩ := Early.robust_radius (hg w hw).1 (H.first w hw).cd hpos
    Arc.seed_compact (fun z hz => lt_of_lt_of_le (by positivity : 0 < (1/4:ℝ)^2/u)
      (Arc.seed_energy H.lower hbox z hz)) T
  obtain ⟨q,ε,hq,hqs,hε,hd,hu',he⟩ := ready (hg w hw).1 (H.first w hw).cd
    (H.bounds hw) hf hk hv' hv (half_pos H.lower) (show 0 < 2*u by positivity)
    (Early.grad_pos hu c)
  have ht' : 0 < min ε r := lt_min hε hr
  exact ⟨min q (min ε r),min ε r,lt_min hq ht',(min_le_left _ _).trans hqs,ht',
    (min_le_left _ _).trans hd,(min_le_left _ _).trans hu',
    he.shrink (min_le_left _ _) (min_le_left _ _),
    hR.shrink ht' (min_le_right _ _),min_le_right _ _⟩

variable (p : Arc.Plan S G μ c u 2 τ T (strongRequirement T c u) χ M N)

theorem strong_ready (j : Fin M) :
    Ready 2 T (c/2) (2*u) (Early.gradCap c u) (p.z.w j)
      (p.z.item j).d p.s (p.z.item j).radius := by
  have h : Ready 2 T (c/2) (2*u) (Early.gradCap c u) (p.z.w j)
      (p.z.item j).d (p.z.item j).size (p.z.item j).radius := (p.z.item j).extra.1
  exact h.shrink (p.s_le j) le_rfl

theorem strong_close (j : Fin M) (q : Fin N) :
    ∃ z ∈ Arc.seedSet, near (p.B q) z (p.z.item j).radius := by
  obtain ⟨z,hz,hb⟩ := p.cover.close q
  exact ⟨z,hz,fun x hx => (hb x hx).trans ((p.s_le j).trans (p.z.item j).extra.2.2)⟩

theorem strong_pad (j : Fin M) : Pad p.P (p.z.item j).d :=
  ⟨⟨p.φ,p.r,p.u,p.r_pos,p.r_le j,p.u_ge j,p.pad,p.input⟩,p.norm⟩

end Helmholtz.Nontrapping.ShellGain.Late
end
