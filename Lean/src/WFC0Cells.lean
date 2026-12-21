import WFC0Actual
import WFC3Normalize

/-! TeX 2600–2654. For one lens, choose a single integer-indexed
sequence. Both limits and the physical scattering estimates use it. -/
noncomputable section
open Filter Helmholtz.Data Helmholtz.Instability Helmholtz.Instability.Strip
namespace Helmholtz.Critical.WFC0

variable {R P : ℕ} (h : LensData R P) {ε η r : ℝ}

theorem cells (he : 0 < ε) (hle : η ≤ ε/4) (ht : Tiny h η)
    (hr : 2 ≤ r) {J : ℕ} (hJ : 4*r^2 < (J:ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∃ p : ℕ → Pair ε, ∀ᶠ K : ℝ in atTop,
      let H := (⌈K⌉₊ : ℝ)
      let N := scaleAt J H
      let a := amplitude h.mass r J H
      let x := p ⌈K⌉₊
      c ≤ h.mass N ∧ Matches h N a x ∧ gap x = 2*a*h.mass N ∧
        gap x = H^(-(1/r)) ∧ 0 < a ∧ a ≤ (N^3)⁻¹ ∧
        ‖actual.contrast x.val.1‖ < η ∧ ‖actual.contrast x.val.2‖ < η := by
  obtain ⟨c,hc,hm⟩ := h.mass_positive
  have hrz := realized h he hle ht
  obtain ⟨A,_,hs⟩ := h.twins
  have samples : ∀ᶠ N : ℝ in atTop, ∀ a : ℝ, 0 < a → a ≤ (N^3)⁻¹ →
      ∃ x : Pair ε, Matches h N a x ∧ gap x = 2 * |a| * h.mass N := by
    filter_upwards [hrz,eventually_ge_atTop A] with N hn hN
    intro a ha ha'
    have hp : |a| ≤ (N^3)⁻¹ := (abs_of_pos ha).le.trans ha'
    obtain ⟨u,v,hu,hv,_,_,_,_,_,_,hg⟩ := hs N hN a hp
    exact ⟨⟨(u,v),(hn a hp u hu).1,(hn (-a) (by rwa [abs_neg]) v hv).1⟩,⟨hu,hv⟩,hg⟩
  obtain ⟨p,hp⟩ := signed_samples (Matches h) gap (Q:=h.mass) hc hm hr hJ samples
  refine ⟨c,hc,p,?_⟩
  have hJ0 : 0 < (J:ℝ) := by nlinarith
  filter_upwards [hp,slab (Q:=h.mass) hc hm hr hJ,(scale_tends hJ0).eventually hrz]
    with K hx ha hn
  obtain ⟨hb,hs',hg,heq⟩ := hx
  obtain ⟨_,hpos,hu,_⟩ := ha
  have ha' := (abs_of_pos hpos).le.trans hu
  exact ⟨hb,hs',hg,heq,hpos,hu,(hn _ ha' _ hs'.1).2,
    (hn _ (by rw [abs_neg];exact ha') _ hs'.2).2⟩

theorem near_background {n₀ : Medium} (h₀ : ∀ z, n₀.n z = 1 + h.model.r z) (j : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℝ, 1 ≤ N → ∀ a : ℝ, 0 < a → ∀ x : Pair ε,
      Matches h N a x → ∀ m ≤ j, max (cj m x.val.1 n₀) (cj m x.val.2 n₀) ≤ D*a*N^j := by
  obtain ⟨D,hD,hd⟩ := cj_ripple h.model.norm h.model.sc h.model.cc j
  refine ⟨D,hD,?_⟩
  intro N hN a ha x hx m hm
  have hp := hd N hN a x.val.1 n₀ (fun z => by
    rw [hx.1,h₀,P1Flow.Model.sampleCoefficient,P1Flow.medium,add_sub_cancel_left]; rfl) m hm
  have hn := hd N hN (-a) x.val.2 n₀ (fun z => by
    rw [hx.2,h₀,P1Flow.Model.sampleCoefficient,P1Flow.medium,add_sub_cancel_left]; rfl) m hm
  rw [abs_of_pos ha] at hp
  rw [abs_neg,abs_of_pos ha] at hn
  exact max_le hp hn

#print axioms cells
#print axioms near_background
end Helmholtz.Critical.WFC0
end
