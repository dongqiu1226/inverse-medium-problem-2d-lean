import InxLocalized
import InxChannelsOdd

/-!
TeX 2296–2482. One product GQ and one observation are used for the
three incidence channels. The zero-frequency correction in the
off-axis construction is internal, as is the Thue–Morse cancellation.
-/
noncomputable section

namespace Helmholtz.Instability.PatchChain
open Helmholtz.Instability.OffAxis Helmholtz.Instability.Strip
variable {E S I Ω W X V Y₀ : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup S] [Module ℝ S] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Y₀] [Module ℂ Y₀]

theorem flat_pairing
    {n : ℝ → ℝ → ℝ} {a b δ : ℝ} {D : Set (ℝ × ℝ)}
    {Γ : Wavefront E} {L : Submodule ℂ (Op E)} {K : Submodule ℂ E} {P G : Op E}
    {p : Jets S I} {J : ℕ} {R : ℝ} {Z : ℤ → Op E} {M W₀ Y H q : Op E}
    {T U : Action S} {Q : Family S →+ Op E} {hp : Chart p (Real.sqrt δ) R}
    (h : FreeOutside n) (hf : SmallForce n) (hz : HorizontalSlab n a b)
    (hd : 0 < δ) (hu : δ < 1/8) (hD : ∀ z ∈ D, z.1 ∈ Set.Ioo a b)
    (hl : Localizes Γ L D) (hout : Outgoing n Γ K G)
    (hG : ∀ y ∈ K, P (G y) = y) (hg : ∀ y ∈ K, G (P y) = y)
    (law : LeftRules hp J L P M W₀ Y H (cone n D δ Γ) T U Q)
    (phase : PhaseDifferentiation P Y M W₀ Z) (hR : 0 ≤ R) (hJ : 3 ≤ J)
    (hZ : PhaseLaw Z q) (hm : ClosedProducts L) (hq : q ∈ L)
    (hloc : Localized L Z (cone n D δ Γ) K)
    {u uPlus uMinus u₀ : E} (hsplit : u=uPlus+uMinus+u₀)
    (hx : u₀ ∈ cone n D δ Γ) (hcut : ∀ A ∈ L, A (P u₀) = 0)
    (O : E →ₗ[ℂ] Readout J Ω) (ho : ∀ y ∈ K, O (P y) = 0)
    {r : ℕ} (hplus : AxisData W X r false G (modulated Z q) uPlus O)
    (hminus : AxisData V Y₀ r true G (modulated Z q) uMinus O)
    {d : ℕ} (hord : d < 2*r) (hodd : d%2=1) {f : Values Ω}
    (he : observe J Ω f = O (modulated Z q (((G*modulated Z q)^(d-1)) u))) :
    Flat J f := by
  have hk (A : Op E) (ha : A ∈ L) (x : E) (hx : x ∈ cone n D δ Γ) : A x ∈ K := by
    simpa only [hZ.1,one_mul] using hloc 0 A ha x hx
  have hprop := off_axis_propagates h hf hz hu hD hl hout hk hG
  have hinv := invertible law phase (Real.sqrt_pos.mpr hd) hR (by omega : 0 < J) (2*r)
  have h₀ := odd_output hZ hm hq hinv hloc hprop hx hcut hg O ho
    (by omega : d-1 < 2*r) (by omega)
  rw [← observed_zero,he,← pairing_power]
  exact three_channels hsplit hplus hminus h₀ hord hodd

#print axioms flat_pairing

end Helmholtz.Instability.PatchChain
end
