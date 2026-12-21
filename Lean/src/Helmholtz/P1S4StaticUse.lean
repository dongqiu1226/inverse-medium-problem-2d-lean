import Helmholtz.P1S4Static
import Helmholtz.P1S4LocalShort
import Helmholtz.P1S4PhysicalLeg

/-! Lemmas 4.2, 4.4, and 4.7, C. One time-independent
localization problem suffices for all three uses. Its hypotheses
are stated separately, without any assumption on propagated kernels.
This is a reduction, not a proof of the static calculus. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual Helmholtz.P1S4Profile Helmholtz.P1S4Resolvent
open Helmholtz.P1Path Helmholtz.P1S4Regular Helmholtz.P1S4Local
open Helmholtz.P1S4Reference Helmholtz.P1S4Mean Helmholtz.P1S4Global
open scoped InnerProduct
namespace Helmholtz.P1S4Moving

def Calculus : Prop :=
  ∀ (m : ℝ → Plane → ℝ) (b c : Interfaces.Kernel) (B D : ℝ → Op) (χ : ℝ → ℝ) (T ε : ℝ),
    Smoothing m → Cutoff b B → Cutoff c D → Profile χ → 0 ≤ T → 0 < ε →
    Static m b c B D χ T ε

variable {m n : ℝ → Plane → ℝ} {Ψ Φ : ℝ → Flow}
    {χ : ℝ → ℝ} {b d : Symbol} {T δ : ℝ}

theorem Calculus.propagation (hc : Calculus) (hm : Smoothing m) (hu : LimitUniqueness m)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    {u v : Interfaces.Kernel} {B D : ℝ → Op} (hb : Cutoff u B) (hd : Cutoff v D)
    (h₁ : Momentum u) (h₂ : Momentum v) (H : Profile χ)
    {S : Set Pair} (hS : IsCompact S) (hT : 0 < T) (he : 0 < δ) :
    ∃ U W, PropagationInput m Ψ (operator m χ) U W u v B D χ S T δ :=
  P1S4Resolvent.propagation hm hu Ψ hΨ hb hd h₁ h₂ H.smooth H.compact H.positive hS hT he
    ((hc m u v B D χ T δ hm hb hd H hT.le he).charts hm Ψ)

theorem Calculus.gain (hc : Calculus) (hm : Smoothing m) (hu : LimitUniqueness m)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (hb : Pure b) (H : Profile χ) : Gain m b (core m b χ) := by
  apply from_tracks hm hb H
  intro R hR D _ ε he p
  obtain ⟨κ,hk,hk',hsep⟩ := fixed_enlargement hm hu hΨ hb H he hR p
  have hs := P1S4Local.smooth hm hR p
  have h₀ := hc (medium m p) _ _ _ _ χ 1 κ hs (final_cutoff hk)
    (gate_cutoff p hb hk) H zero_le_one hk
  have hr := P1S4Global.rapid _ hs (unique_scaled hm hu p) _ (scaled_trajectory hm hΨ p)
    _ _ _ _ zero_le_one hk (h₀.charts hs _)
  apply decay_from_norm hm H hb p hk
  intro j
  obtain ⟨C,hC,hj⟩ := hr j
  refine ⟨C,hC,?_⟩
  filter_upwards [hsep,experiment_norm hm H hb hR p hk,hj] with e h₁ h₂ h₃ hs'
  rw [h₂]
  exact h₃ _ (by rw [abs_neg]; exact (p e).span_abs) (h₁ hs')

theorem Calculus.short (hc : Calculus)
    (hm : Smoothing m) (hn : Smoothing n)
    (hu : LimitUniqueness m) (hv : LimitUniqueness n)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (hΦ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (n h) z (fun t => Φ h t z))
    {l R c : ℝ} (hw : Cutoffs b d χ l R c) (hp : tsupport χ ⊆ Ioi 0) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ e f : Symbol, Pure e → Pure f →
    ∀ L : Plane → ℂ, Continuous L → HasCompactSupport L →
    ∀ ω : ℝ → ℂ, ContDiff ℝ 1 ω → HasCompactSupport ω → ω 0 = 1 →
    (∀ s, ω s ≠ 0 → |s| ≤ τ) →
    ShortGoal m n b d χ (integralOp (two m n b d e f χ ω))
      (integralOp (restricted m n b d χ L ω)) (quantization (fun y => L y^2)) := by
  have H : Profile χ := ⟨hw.χSmooth,hw.χCompact,hp⟩
  exact short_one hm hn hw hp (hc.gain hm hu hΨ ⟨hw.bSmooth,hw.bCompact⟩ H)
    (hc.gain hn hv hΦ ⟨hw.dSmooth,hw.dCompact⟩ H)

def Calculus.leg (hc : Calculus) (hm : Smoothing m) (hu : LimitUniqueness m)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    {φ : Flow} (hφ : Close Ψ φ) (hb : Pure b) (hd : Pure d) (H : Profile χ)
    {p q : Phase} (hs : near d p δ) (hf : near b q δ) (hT : 0 ≤ T) (he : 0 < δ) :
    PhysicalLeg T δ φ p q :=
  ⟨m,Ψ,b,d,χ,hm,hu,hΨ,hφ,H,hb,hd,hs,hf,
    (hc m _ _ _ _ χ T δ hm hb.cutoff hd.cutoff H hT he).charts hm Ψ⟩

#print axioms Calculus.propagation
#print axioms Calculus.gain
#print axioms Calculus.short
#print axioms Calculus.leg
end Helmholtz.P1S4Moving
end
