import Helmholtz.P1S6PhysicalRetreat

/-! Lemma 6.2, lines 2310–2332. Class C. Closedness and propagation through sufficiently short times suffice for reaching any preceding source on a compact ray segment. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))


open Filter Topology
variable {U V : Set (E × E)}

/-- Local propagation in the open disk, away from the source. -/
def localFlow (U V : Set (E × E)) : Prop :=
  ∀ x ∈ U, ‖x.1‖ < 4 → x ∉ V → M.Char x ∧ ∀ᶠ r in 𝓝 (0:ℝ), M.frozen lee 1 0 r x ∈ U

theorem lift_path (hc : IsClosed U) (hf : M.localFlow lee U V)
    {x : E × E} (hx : x ∈ U) {s : ℝ} (hs : s ≤ 0)
    (hd : ∀ r ∈ Icc s 0, ‖(M.frozen lee 1 0 r x).1‖ ≤ 5/2)
    (hm : ∀ r ∈ Icc s 0, M.frozen lee 1 0 r x ∉ V) : M.frozen lee 1 0 s x ∈ U := by
  let H : Set ℝ := {r | M.frozen lee 1 0 r x ∈ U}
  have h₁ : IsClosed H := hc.preimage ((M.frozen_smooth lee 1 0).comp
    (continuous_id.prodMk (continuous_const (y:=x))))
  have h₂ : Icc s 0 ⊆ interior H ∪ Hᶜ := by
    intro r hr
    by_cases h : r ∈ H
    · left
      apply mem_interior_iff_mem_nhds.mpr
      have ht : Tendsto (fun t : ℝ => t-r) (𝓝 r) (𝓝 0) := by
        simpa only [sub_self] using
          (show Tendsto (fun t : ℝ => t-r) (𝓝 r) (𝓝 (r-r)) from tendsto_id.sub tendsto_const_nhds)
      have ha := (hf _ h (lt_of_le_of_lt (hd _ hr) (by norm_num)) (hm _ hr)).2
      filter_upwards [ht.eventually ha] with y hy
      rwa [M.frozen_group,add_sub_cancel] at hy
    · exact Or.inr h
  have h₃ : Disjoint (interior H) Hᶜ := disjoint_left.mpr fun _ ha hb => hb (interior_subset ha)
  rcases isPreconnected_Icc.subset_or_subset isOpen_interior h₁.isOpen_compl h₃ h₂ with hh|hh
  · change s ∈ H
    exact interior_subset (hh ⟨le_rfl,hs⟩)
  exact False.elim ((hh ⟨hs,le_rfl⟩) (show M.frozen lee 1 0 0 x ∈ U by rwa [M.frozen_init]))

theorem preceding_source (bg : M.Background) (hc : IsClosed U) (hf : M.localFlow lee U V)
    (hout : ∀ y ∈ U, ‖y.1‖ = 5/2 → inner ℝ y.1 y.2 < -(1/20) → ‖y.2‖ < 2 → False)
    {x : E × E} (hx : x ∈ U) (hd : ‖x.1‖ ≤ 1/2) :
    x ∈ V ∨ M.Char x ∧ ∃ r ∈ Ico (-19:ℝ) 0,
      ‖(M.frozen lee 1 0 r x).1‖ ≤ 5/2 ∧ M.frozen lee 1 0 r x ∈ V := by
  by_cases h : x ∈ V
  · exact Or.inl h
  have hchar := (hf x hx (by linarith) h).1
  refine Or.inr ⟨hchar,?_⟩
  obtain ⟨s,hs,hy⟩ := M.retreat lee bg hd hchar
  obtain ⟨he,hg,hp,hh⟩ := hy _ rfl
  by_contra! ha
  apply hout _ (M.lift_path lee hc hf hx hs.2 hh ?_) he hg hp
  intro r hr
  rcases hr.2.eq_or_lt with he|he
  · rwa [he,M.frozen_init]
  exact ha r ⟨hs.1.trans hr.1,he⟩ (hh r hr)


#print axioms localFlow
#print axioms lift_path
#print axioms preceding_source
end Model
end Helmholtz.Instability.P1Flow

