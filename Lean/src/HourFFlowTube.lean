import HourFClock

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open Helmholtz.Instability.Sphere

/-! Compactness of the complete backwards tube and the margin needed
by Egorov. Both the angular aperture and nearby energy shells get an
open tolerance. No transport assumption on a patch family is used. -/

variable {M : Model ℂ} {lee : LeeFlow (Phase ℂ)}
    {G : Set ℂ} {H V : Set PhasePt} {«λ₀» T : ℝ}

def backwardSet (M : Model ℂ) (lee : LeeFlow (Phase ℂ)) («λ₀» T : ℝ) (H : Set PhasePt) :=
  Function.uncurry (track M lee) ''
    ((H ×ˢ Icc 0 (T/«λ₀»)) ∩ {p | Function.uncurry (elapsed M lee «λ₀») p ≤ T})

theorem backward_compact (bg : M.Background) (hH : IsCompact H) :
    IsCompact (backwardSet M lee «λ₀» T H) :=
  ((hH.prod isCompact_Icc).inter_right
    (isClosed_le (elapsed_cont lee bg «λ₀») continuous_const)).image (track_cont lee bg)

theorem backward_inside (bg : M.Background) («hλ» : 0 < «λ₀»)
    (he : Backwards M lee «λ₀» G H T) :
    backwardSet M lee «λ₀» T H ⊆ phaseOpen M G := by
  rintro _ ⟨⟨x,s⟩,⟨⟨hx,hs⟩,ht⟩,rfl⟩
  obtain ⟨hc,b,hb,he,hG⟩ := he x hx
  have ht' : opticalTime M lee «λ₀» (reverseP x) s ≤ T := by
    change opticalTime M lee «λ₀» (launch M x) s ≤ T at ht
    rwa [launch_char bg hc] at ht
  have hs' : s ≤ b := by
    by_contra! hn
    have h₁ := clock_lower lee bg «hλ» (reverseP x) hn.le
    have h₂ := mul_pos «hλ» (sub_pos.mpr hn)
    linarith
  change (track M lee x s).1 ∈ G ∧ 1/2 < radialNorm M (track M lee x s)
  constructor
  · simp only [track,launch_char bg hc]
    exact hG s ⟨hs.1,hs'⟩
  rw [radial_char bg (track_char lee bg hc s)]
  norm_num

theorem path_neighbourhood (bg : M.Background) («hλ» : 0 < «λ₀») (hT : 0 < T)
    (hG : IsOpen G) (hH : IsCompact H) (hh : H ⊆ phaseOpen M G)
    (hV : IsOpen V) (he : backwardSet M lee «λ₀» T H ⊆ V) :
    ∃ W : Set PhasePt, IsOpen W ∧ H ⊆ W ∧ W ⊆ phaseOpen M G ∧
      ∀ x ∈ W, BackPath M «λ₀» T x V := by
  let R := {p | T < Function.uncurry (elapsed M lee «λ₀») p} ∪
    Function.uncurry (track M lee) ⁻¹' V
  have ho : IsOpen R := (isOpen_lt continuous_const (elapsed_cont lee bg «λ₀»)).union
    (hV.preimage (track_cont lee bg))
  have hsub : H ×ˢ Icc 0 (T/«λ₀») ⊆ R := by
    intro p hp
    rcases lt_or_ge T (Function.uncurry (elapsed M lee «λ₀») p) with h|h
    · exact Or.inl h
    exact Or.inr (he ⟨p,⟨hp,h⟩,rfl⟩)
  obtain ⟨W,S,hW,_,h₁,h₂,h₃⟩ := generalized_tube_lemma hH isCompact_Icc ho hsub
  refine ⟨W ∩ phaseOpen M G,hW.inter (phase_open bg hG),
    fun _ hx => ⟨h₁ hx,hh hx⟩,inter_subset_right,?_⟩
  intro x hx
  apply back_path lee bg «hλ» hT hx.2.2
  intro s hs ht
  have hp : (x,s) ∈ R := h₃ ⟨hx.1,h₂ hs⟩
  exact hp.resolve_left (not_lt.mpr ht)

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
