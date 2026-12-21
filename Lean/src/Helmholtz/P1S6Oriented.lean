import Helmholtz.P1S6AxisVisits
import Helmholtz.P1S6ResolventFlow

/-! Lemma 6.2, lines 2310–2332. Class C. A cone source propagates only along its signed strip order. Both orientation choices and the case of observation at the source are included. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone

open Hankel
variable (M : Model ℂ) (lee : LeeFlow (Phase ℂ))
  {t : ℕ → ℝ} {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ} {B : ℂ → ℂ}
  {F : ℕ → LocalOp} {u : ℕ → Waves area} {A : Op ℂ LocalOp}
variable {e d : ℂ} {a b w c σ l : ℝ}

theorem oriented (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1) (hl : Tendsto t atTop (𝓝 0)) (ha : StrictAnti t)
    (hk : Realizes volume (density χ) K) (hr : 2*π*χ.rOut ≤ 1/32)
    (hw : WeylTest coordinates K A) (hz : ZeroEstimate A) (hp : LocalPrinciple A lee)
    (hB : Outgoing B) (hu : Fundamental B)
    (hf : ∀ i, Represents area (F i) (radial coordinates (t i) B))
    (hg : ∀ i, GPSDirect (t i) (F i))
    (hs : M.Channel e d a b w c) (hσ : |σ| = 1) (hlc : c ≤ l)
    (hsrc : ∀ i, sourceCut (u i) = u i) (hm : Moderate t u)
    (hcone : ∀ y ∈ WF A t u, ‖y.1‖ ≤ 5/2 →
      InStrip e d y.1 a b w ∧ M.Char y ∧ l ≤ σ * inner ℝ e y.2)
    {x : ℂ × ℂ} (hd : ‖x.1‖ ≤ 1/2) (hi : InStrip e d x.1 a b w)
    (hx : x ∈ WF A t (fun i => R M (F i) (u i))) :
    M.Char x ∧ l ≤ σ * inner ℝ e x.2 ∧ ∃ y ∈ WF A t u, ‖y.1‖ ≤ 5/2 ∧
      inner ℝ e x.2 = inner ℝ e y.2 ∧ (x = y ∨ σ * inner ℝ e y.1 < σ * inner ℝ e x.1) := by
  have he := resolvent_rel M lee bg hb ht ht' hl ha hk hr hw hz hp hB hu hf hg hsrc hm hd hx
  rcases he with he|⟨y,hy,hd',hc,s,hst,he⟩
  · have hd' : ‖x.1‖ ≤ 5/2 := by linarith
    obtain ⟨_,hc,hl'⟩ := hcone x he hd'
    exact ⟨hc,hl',x,he,hd',rfl,Or.inl rfl⟩
  obtain ⟨hy',_,hl'⟩ := hcone y hy hd'
  have hp' : c ≤ |inner ℝ e y.2| := by
    have hh := (hlc.trans hl').trans (le_abs_self _)
    rwa [abs_mul,hσ,one_mul] at hh
  obtain ⟨hξ,hx',_⟩ := M.visit_path lee hs hc hy' hi hst he (Or.inl hp')
  refine ⟨by rw [← he];exact M.char_flow lee hc s,by rwa [hξ],y,hy,hd',hξ,Or.inr ?_⟩
  have hpos : 0 < σ * inner ℝ e y.2 := by linarith [hs.aperture]
  rw [← sub_pos,← mul_sub,hx',show σ * (2 * inner ℝ e y.2 * s) =
      2 * (σ * inner ℝ e y.2) * s by ring]
  exact mul_pos (mul_pos (by norm_num) hpos) hst.1

theorem upstream (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1) (hl : Tendsto t atTop (𝓝 0)) (ha : StrictAnti t)
    (hk : Realizes volume (density χ) K) (hr : 2*π*χ.rOut ≤ 1/32)
    (hw : WeylTest coordinates K A) (hz : ZeroEstimate A) (hp : LocalPrinciple A lee)
    (hB : Outgoing B) (hu : Fundamental B)
    (hf : ∀ i, Represents area (F i) (radial coordinates (t i) B))
    (hg : ∀ i, GPSDirect (t i) (F i))
    (hs : M.Channel e d a b w c) (hσ : |σ| = 1) (hlc : c ≤ l)
    (hsrc : ∀ i, sourceCut (u i) = u i) (hm : Moderate t u)
    (hcone : ∀ y ∈ WF A t u, ‖y.1‖ ≤ 5/2 →
      InStrip e d y.1 a b w ∧ M.Char y ∧ l ≤ σ * inner ℝ e y.2)
    {x : ℂ × ℂ} (hd : ‖x.1‖ ≤ 1/2) (hi : InStrip e d x.1 a b w)
    (hsep : ∀ y ∈ WF A t u, ‖y.1‖ ≤ 5/2 → σ * inner ℝ e x.1 < σ * inner ℝ e y.1) :
    x ∉ WF A t (fun i => R M (F i) (u i)) := by
  intro hx
  obtain ⟨_,_,y,hy,hd',_,hh⟩ := oriented M lee bg hb ht ht' hl ha hk hr hw hz hp hB hu hf hg hs hσ hlc hsrc hm hcone hd hi hx
  rcases hh with rfl|hh
  · exact lt_irrefl _ (hsep _ hy hd')
  exact hh.not_ge (hsep y hy hd').le


#print axioms oriented
#print axioms upstream
end Cone
end Helmholtz.Instability.P1HS

