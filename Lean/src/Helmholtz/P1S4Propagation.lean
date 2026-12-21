import Helmholtz.P1S4WaveCFC
import Helmholtz.P1S4CompactProp

/-! Lemma 4.2, C. Compact momentum cutoffs. For the spectral
propagator defined by the resolvent, only the finite-step microlocal
construction remains an extra hypothesis. The two kernels, every
derivative budget and the h^(-2) estimate are constructed here. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Embed Helmholtz.P1S4Calculus
open Helmholtz.P1S4Mean Helmholtz.P1S4Global
open scoped Real InnerProduct Classical ContDiff
namespace Helmholtz.P1S4Resolvent

theorem select {X : Type} [Zero X] {P : ℝ → X → Prop}
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ x, P r x) :
    ∃ f : ℝ → X, ∀ᶠ r in 𝓝[>] (0:ℝ), P r (f r) := by
  refine ⟨fun r => if hh : ∃ x, P r x then hh.choose else 0,?_⟩
  filter_upwards [h] with r hr
  rw [dif_pos hr]
  exact hr.choose_spec

theorem cutoff_kernel {b c : Kernel} {B D : ℝ → Op} (hb : Cutoff b B) (hd : Cutoff c D)
    (h₁ : Momentum b) (h₂ : Momentum c) (A : ℝ → ℝ → Op) :
    ∃ W : ℝ → ℝ → Pair → ℂ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t,
      Continuous (W h t) ∧ Represents (localized B D A h t) (W h t) := by
  obtain ⟨_,_,hl,hr⟩ := both hb hd h₁ h₂
  obtain ⟨_,_,h₃⟩ := realizations hb hl 0
  obtain ⟨_,_,h₄⟩ := realizations hd hr 0
  refine select (P:=fun h (W : ℝ → Pair → ℂ) => ∀ t,
    Continuous (W t) ∧ Represents (localized B D A h t) (W t)) ?_
  filter_upwards [h₃,h₄] with h hu hv
  obtain ⟨u,hu,_⟩ := hu
  obtain ⟨v,hv,_⟩ := hv
  exact ⟨fun t => kernel (A h t) u v,fun t =>
    ⟨(smooth_kernel hu hv _).continuous,actual hu hv _⟩⟩

theorem propagation {m : ℝ → Plane → ℝ} (hs : Smoothing m) (hu : LimitUniqueness m)
    (Ψ : ℝ → ℝ → Pair → Pair)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    {b c : Kernel} {B D : ℝ → Op} (hb : Cutoff b B) (hd : Cutoff c D)
    (h₁ : Momentum b) (h₂ : Momentum c) {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (hp : tsupport χ ⊆ Ioi 0) {S : Set Pair} (hS : IsCompact S)
    {T ε : ℝ} (hT : 0 < T) (he : 0 < ε)
    (hcharts : Charts m Ψ b c χ (localized B D (operator m χ)) T ε) :
    ∃ U W, PropagationInput m Ψ (operator m χ) U W b c B D χ S T ε := by
  obtain ⟨C,hC,h₃⟩ := uncut hs hc.continuous hk hp
  obtain ⟨U,hU⟩ := select h₃
  obtain ⟨W,hW⟩ := cutoff_kernel hb hd h₁ h₂ (operator m χ)
  obtain ⟨L,hL,h₄⟩ := norm_bound hc.continuous hk
  refine ⟨U,W,hs,hu,hΨ,hc,hk,hp,hb,hd,hS,hT,he,?_,?_⟩
  · filter_upwards [hU,hW] with h H K t _
    exact ⟨(H t).1,(K t).1,(H t).2.1,(K t).2⟩
  apply compact_bounds m hs hu Ψ hΨ hb hd h₁ h₂ χ _ hT.le he hcharts
  · exact ⟨L,hL,Eventually.of_forall fun h t _ => h₄ _ h t⟩
  · exact hW.mono fun _ H t _ => H t
  · exact ⟨C,hC,hU.mono fun _ H t _ => (H t).2.2⟩

#print axioms select
#print axioms cutoff_kernel
#print axioms propagation
end Helmholtz.P1S4Resolvent
end
