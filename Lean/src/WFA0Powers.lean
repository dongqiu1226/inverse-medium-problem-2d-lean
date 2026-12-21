import WFA0Regular

/-! Lemma 4.2. Apply elliptic regularity to finite powers only.
At fixed h all orders are needed, but no common bound over those orders. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Embed Helmholtz.P1S4Calculus
open Helmholtz.P1S4Resolvent Helmholtz.P1S4Profile
open scoped ContDiff InnerProduct
namespace Helmholtz.WFA0

def FixedPowers (m : ℝ → Plane → ℝ) : Prop :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ j : ℕ, ∃ n : ℕ, ∃ u : Plane → State, ContDiff ℝ j u ∧
    ∀ f : State, ⇑((P1S4Resolvent.resolvent (m h) h ^ n) f) =ᵐ[volume]
      fun x => inner ℂ (u x) f

theorem fixed_band {m : ℝ → Plane → ℝ} (hs : Smoothing m)
    (hp : FixedPowers m) {η : ℝ → ℝ} (H : Profile η) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, ∃ u, Realization (operator m η h t) u := by
  obtain ⟨c,C,hc,hC,h₂⟩ := hs.1
  obtain ⟨D,_,hd⟩ := read_band hs H
  filter_upwards [h₂,hp,hd] with h hm hpow hv t
  obtain ⟨v,hv⟩ := hv t
  refine ⟨v,⟨contDiff_infty.mpr ?_,hv.acts⟩⟩
  intro j
  obtain ⟨n,u,hu,he⟩ := hpow j
  obtain ⟨L⟩ := exists_model h hc hC hm.1.continuous hm.2
  have hj : IsSelfAdjoint L.J := (star_eq_adjoint _).trans L.self_J
  obtain ⟨_,_,h₃⟩ := extract n H.smooth.continuous H.compact H.positive (div_pos hC hc)
  obtain ⟨V,hV,_⟩ := h₃ L.J hj L.norm_J h t
  rw [L.realizes] at he
  rw [operator,L.realizes,hV] at hv
  have hf : ContDiff ℝ j (fun x => (V†) (u x)) :=
    (V†).restrictScalars ℝ |>.contDiff.comp hu
  have heq : v = fun x => (V†) (u x) := by
    apply unique_read hv hf.continuous
    intro f
    filter_upwards [he (V f)] with x hx
    change (L.J ^ n) (V f) x = _
    rw [hx,adjoint_inner_left]
  exact heq.symm ▸ hf

theorem propagation_of_powers {m : ℝ → Plane → ℝ} (hs : Smoothing m) (hu : LimitUniqueness m)
    (Ψ : ℝ → ℝ → Pair → Pair)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    {b c : Kernel} {B D : ℝ → Op} (hb : Cutoff b B) (hd : Cutoff c D)
    {χ : ℝ → ℝ} (H : Profile χ) {S : Set Pair} (hS : IsCompact S)
    {T ε : ℝ} (hT : 0 < T) (he : 0 < ε)
    (hp : FixedPowers m) (hbudget : PowerRows m)
    (hstat : P1S4Moving.Static m b c B D χ T ε) :
    ∃ U W, PropagationInput m Ψ (operator m χ) U W b c B D χ S T ε :=
  propagation hs hu Ψ hΨ hb hd H hS hT he
    (fun _ G => band_rows hs hbudget G ((fixed_band hs hp G).mono fun _ h => h 0)) hstat

#print axioms fixed_band
#print axioms propagation_of_powers
end Helmholtz.WFA0
end
