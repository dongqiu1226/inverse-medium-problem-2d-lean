import Helmholtz.P1S4StaticUse

/-! Lemmas 4.4 and 4.8, line 1209. Choose the physical time
window for two large output symbols before shrinking their supports.
The operator constants may still depend on the smaller symbols. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual Helmholtz.P1S4Profile Helmholtz.P1S4Regular
open Helmholtz.P1ShortJoin Helmholtz.P1S4Short Helmholtz.P1S4Moving
open Helmholtz.P1Path
namespace Helmholtz.WFA3

def Inside (b B : Symbol) : Prop := ∀ x ξ, b x ξ ≠ 0 → B x ξ ≠ 0

variable {m n : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {b d B D : Symbol} {l R c : ℝ}

theorem gain_mono {W : Term} (hb : Inside b B) (hw : Gain m b W) : Gain m B W := by
  intro R hR ε he N
  obtain ⟨C,hC,h⟩ := hw R hR ε he N
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with h hg x y t hr hs
  exact hg x y t hr (fun ξ hξ => hs ξ (hb x ξ hξ))

theorem inherited_cutoffs (hw : Cutoffs B D χ l R c)
    (hb : Pure b) (hd : Pure d) (hi : Inside b B) (hj : Inside d D) :
    Cutoffs b d χ l R c :=
  ⟨hw.lower,hw.radius,hw.angle,hb.smooth,hd.smooth,hw.χSmooth,hb.compact,hd.compact,
    hw.χCompact,fun x ξ η hξ hη => hw.annuli x ξ η (hi x ξ hξ) (hj x η hη)⟩

theorem short_before_shrinking (hc : Calculus)
    (hm : Smoothing m) (hn : Smoothing n)
    (hu : LimitUniqueness m) (hv : LimitUniqueness n)
    {Ψ Φ : ℝ → Flow}
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (hΦ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (n h) z (fun t => Φ h t z))
    (hw : Cutoffs B D χ l R c) (hp : tsupport χ ⊆ Ioi 0) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ b d : Symbol, Pure b → Pure d → Inside b B → Inside d D →
    ∀ e f : Symbol, Pure e → Pure f →
    ∀ L : Plane → ℂ, Continuous L → HasCompactSupport L →
    ∀ ω : ℝ → ℂ, ContDiff ℝ 1 ω → HasCompactSupport ω → ω 0 = 1 →
    (∀ s, ω s ≠ 0 → |s| ≤ τ) →
    ShortGoal m n b d χ (integralOp (two m n b d e f χ ω))
      (integralOp (restricted m n b d χ L ω)) (quantization (fun y => L y^2)) := by
  have H : Profile χ := ⟨hw.χSmooth,hw.χCompact,hp⟩
  obtain ⟨τ,hτ,ha⟩ := gain_product hm hn hw
  refine ⟨τ,hτ,?_⟩
  intro b d hb hd hi hj e f he hf L hl hlk ω hω hωk hzero ht
  have h₁ := hc.gain hm hu hΨ hb H
  have h₂ := hc.gain hn hv hΦ hd H
  refine short_actual hm hn (inherited_cutoffs hw hb hd hi hj) hp he hf hl hlk hω hωk hzero ?_ ?_
  · exact ha _ _ (paired_clamp m χ hb he) (paired_bound m hb he H) (paired_bound n hd hf H)
      (gain_mono hi (h₁.paired hm hb he H)) (gain_mono hj (h₂.paired hn hd hf H))
      ω hω.continuous hωk ht
  exact ha _ _ (twist_clamp hm H hb hlk)
    (twist_bound (core_freezing hm H hb).2.1 hl hlk id)
    (twist_bound (core_freezing hn H hd).2.1 hl hlk id)
    (gain_mono hi (h₁.twist hl hlk)) (gain_mono hj (h₂.twist hl hlk)) ω hω.continuous hωk ht

#print axioms gain_mono
#print axioms inherited_cutoffs
#print axioms short_before_shrinking
end Helmholtz.WFA3
end
