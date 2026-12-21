import WFA0Band

/-! Lemma 4.2, endpoint reduction. Static energy regularity and the
static symbolic calculus suffice also for mixed and spatial endpoints. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Embed Helmholtz.P1S4Calculus
open Helmholtz.P1S4Mean Helmholtz.P1S4Global Helmholtz.P1S4Resolvent Helmholtz.P1S4Profile
open scoped ContDiff InnerProduct
namespace Helmholtz.WFA0

theorem lipschitz {W : ℝ → ℝ → Pair → ℂ} {T : ℝ} (hj : Jets W T) :
    LipschitzBudget W T := by
  obtain ⟨k,C,hc,h₁⟩ := hj.2 1
  refine ⟨k,C,hc,?_⟩
  filter_upwards [hj.1,h₁] with h hs hd t ht x y
  have hD : Differentiable ℝ (W h t) := (hs t ht).differentiable (by simp)
  have hB (z : Pair) : ‖fderiv ℝ (W h t) z‖ ≤ C*(h^k)⁻¹ := by
    simpa only [norm_iteratedFDeriv_one] using hd t ht z
  rw [dist_eq_norm]
  exact (convex_univ : Convex ℝ (univ : Set Pair)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hD z) (fun z _ => hB z) (mem_univ y) (mem_univ x)

theorem propagation {m : ℝ → Plane → ℝ} (hs : Smoothing m) (hu : LimitUniqueness m)
    (Ψ : ℝ → ℝ → Pair → Pair)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    {b c : Kernel} {B D : ℝ → Op} (hb : Cutoff b B) (hd : Cutoff c D)
    {χ : ℝ → ℝ} (H : Profile χ) {S : Set Pair} (hS : IsCompact S)
    {T ε : ℝ} (hT : 0 < T) (he : 0 < ε)
    (hr : ∀ η, Profile η → Rows (fun h => operator m η h 0))
    (hstat : P1S4Moving.Static m b c B D χ T ε) :
    ∃ U W, PropagationInput m Ψ (operator m χ) U W b c B D χ S T ε := by
  obtain ⟨η,G,hη⟩ := H.enlarge
  obtain ⟨F,hF,hf⟩ := endpoint H G hη (hr η G) hb
  obtain ⟨L,hL,hl⟩ := endpoint H G hη (hr η G) hd
  obtain ⟨C,hC,h₃⟩ := uncut hs H.smooth.continuous H.compact H.positive
  obtain ⟨U,hU⟩ := P1S4Resolvent.select h₃
  obtain ⟨W,hW⟩ := row_kernel hF hL (operator m χ)
  obtain ⟨R,hR,h₄⟩ := norm_bound H.smooth.continuous H.compact
  have hj : Jets W T := jets hF hL
    ⟨R,hR,Eventually.of_forall fun h t _ => h₄ _ h t⟩ hW
  rw [replace_both hf hl] at hW
  refine ⟨U,W,hs,hu,hΨ,H.smooth,H.compact,H.positive,hb,hd,hS,hT,he,?_,?_⟩
  · filter_upwards [hU,hW] with h A K t _
    exact ⟨(A t).1,(K t).1.continuous,(A t).2.1,(K t).2⟩
  have ha := P1S4Global.rapid m hs hu Ψ hΨ b c χ _ hT.le he (hstat.charts hs Ψ)
  have hp := P1S4Mean.rapid ha
    (hW.mono fun _ H t _ => ⟨(H t).1.continuous,(H t).2⟩) (lipschitz hj)
  exact hj.propagation hp S ⟨C,hC,hU.mono fun _ H t _ => (H t).2.2⟩

#print axioms lipschitz
#print axioms propagation
end Helmholtz.WFA0
end
