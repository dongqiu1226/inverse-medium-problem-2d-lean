import FinishDGramFamily
import FinishDMeasured
import FinishDLong

/-! Lemmas 4.6, 4.7 and 4.8 on the same physical family. All four
phase-space centres in 4.6 can be different. They are chosen after the
common scale and the geometric support radius. The local angular test
only concerns pairs of momenta over a common spatial point. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Measured
open Set Filter MeasureTheory
open scoped Topology ContDiff Real
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators limits OpticalFacts CoreOptics ClassicalFacts
  Escapes BesselNormalization)
open Helmholtz.P1S4Actual (Pure near)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.Paper.SmoothRows (smoothAt)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Concentration.Virial (convergesC1)
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
open Helmholtz.StaticConstruction.Standard
open Helmholtz.Paper.Window (HankelProfile)
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 2048

variable {A : Set Medium} {l u M R r b η S τ : ℝ} {Y : Radial.Profile}
    {Z : Set Phase} {B J : Symbol} {χ : ℝ → ℝ}

/-- Smooth symbols in the prescribed momentum annulus. -/
def RingMask (r b : ℝ) (B : Symbol) :=
  Pure B ∧ ∀ x ξ, B x ξ ≠ 0 → ‖ξ‖ ∈ Icc r b

def Aperture (B J : Symbol) (η : ℝ) :=
  ∀ x ξ ζ, B x ξ ≠ 0 → J x ζ ≠ 0 → η ≤ ‖unitDir ξ + unitDir ζ‖

theorem aperture_box (hχ : Profile χ) (hr : 0 < r) (hb : 0 < b) (hη : 0 < η)
    (hB : RingMask r b B) (hJ : RingMask r b J) (ha : Aperture B J η) :
    Late.AngularBox χ r b η B J := by
  refine ⟨⟨hr,hb,hη,hB.1.smooth,hJ.1.smooth,hχ.smooth,hB.1.compact,hJ.1.compact,
    hχ.compact,?_⟩,fun x ζ hz => (hJ.2 x ζ hz).2⟩
  intro x ξ ζ h₁ h₂
  exact ⟨(hB.2 x ξ h₁).1,(hB.2 x ξ h₁).2,(hJ.2 x ζ h₂).1,ha x ξ ζ h₁ h₂⟩

def OnGramFamily (A : Set Medium) (Z : Set Phase) (D : Operators) (S : ℝ) :=
  ∀ χ : ℝ → ℝ, Profile χ → ∀ r b η : ℝ, 0 < r → 0 < b → 0 < η →
  ∃ (a c T τ s : ℝ) («ω» : ℝ → ℝ), 0 < a ∧ a < c ∧ TimeGap.Energy χ a c ∧
    TimeGap.Clock «ω» T ∧ 0 < τ ∧ 0 < s ∧
    ∀ p ∈ Z, ∀ p' ∈ Z, ∀ q ∈ Z, ∀ q' ∈ Z,
    ∀ B J E F : Symbol,
    RingMask r b B → RingMask r b J → RingMask r b E → RingMask r b F →
    near B p s → near J p' s → near E q s → near F q' s →
    Aperture B J η → Aperture E F η →
    ∀ α : ℝ → ℝ, ContDiff ℝ 1 α → α 0 = 1 → (∀ t, α t ≠ 0 → |t| ≤ 2*π*τ) →
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h ∈ Ioo 0 h₀, ∀ v ∈ A, ∀ w ∈ A,
      Late.GramAt (smoothAt Arc.stencilLaw v.n) (smoothAt Arc.stencilLaw w.n)
        D S a c T B J E F χ «ω» α h C

theorem MeasuredFamily.joint (h : MeasuredFamily A l u Y Z)
    (hk : IsCompact Z) (hz : ∀ z ∈ Z, z.2 ≠ 0) :
    ∃ (S : ℝ) (D : Operators) (V : ℝ), 5 ≤ S ∧ (∀ z ∈ Z, ‖z.1‖+2 ≤ S) ∧
      (∃ (U : Set Arc.Coeff) (J K : ℝ),
        Arc.Experiment A (limits A l u) U Arc.stencilLaw Y D l V J S K 1 (min l 1/2)) ∧
      OnGramFamily A Z D S ∧
      Arc.LongFamily A (limits A l u) Arc.stencilLaw D l V S ∧
      ∀ w : Arc.Coeff, ContDiff ℝ 1 w →
        (∃ v : ℕ → Medium, (∀ i, v i ∈ A) ∧ convergesC1 (fun i => (v i).n) w) →
        ∀ (a b : ℝ) (χ : ℝ → ℝ), TimeGap.Energy χ a b →
          UniformAt D Arc.stencilLaw A w Z χ S a b ∧
          CUniformAt D Arc.stencilLaw A w Z χ S a b ∧
          PaperAt D Arc.stencilLaw A w Z χ S a b := by
  obtain ⟨S,U,D,V,J,K,hs,hs',E,hmeas⟩ := h
  refine ⟨S,D,V,hs,hs',⟨U,J,K,E⟩,?_,E.lemma_4_8,fun w hw hc a b χ hχ =>
    let g := hmeas w hw hc a b χ hχ
    let f := g.complex E hχ
    ⟨g,f,f.paper E hs' hχ⟩⟩
  intro χ hp r b η hr hb hη
  have hx (z) (h : z ∈ Z) : ‖z.1‖ ≤ S := by linarith [hs' z h]
  obtain ⟨a,c,T,τ,s,«ω»,ha,hc,energy,clock,ht,hpos,g⟩ :=
    E.lemma_4_6 hp (by linarith : 1 < S) hk hx hz hr hb hη
  refine ⟨a,c,T,τ,min s 1,«ω»,ha,hc,energy,clock,ht,lt_min hpos one_pos,?_⟩
  intro p h₁ p' h₂ q h₃ q' h₄ B J E F hB hJ hE hF nB nJ nE nF hBJ hEF α hα h₀ hα'
  obtain ⟨C,hC,hbound⟩ := g p h₁ q h₃ B J E F
    (fit hB.1 nB (min_le_right _ _) (hs' p h₁))
    (fit hJ.1 nJ (min_le_right _ _) (hs' p' h₂))
    (fit hE.1 nE (min_le_right _ _) (hs' q h₃))
    (fit hF.1 nF (min_le_right _ _) (hs' q' h₄))
    (fun _ hx => (nB _ hx).trans (min_le_left _ _))
    (fun _ hx => (nE _ hx).trans (min_le_left _ _))
    (aperture_box hp hr hb hη hB hJ hBJ) (aperture_box hp hr hb hη hE hF hEF)
    α hα h₀ hα'
  obtain ⟨h₀,hh,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hbound
  exact ⟨C,h₀,hC,hh,fun _ h => hu h⟩

theorem lemma_4_6_physical {Q : Quantizer} (o : CoreOptics) (c : ClassicalFacts Y)
    (hj : BesselNormalization Y) (p : Fixed.Left Q) (z : Fixed.Composition Q)
    (f : Fixed.Functional Q) (t : Fixed.ScalarTaylor) (lo : Fixed.Lower Q)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP Y) (spec : PositiveSpectralTheorem)
    (hankel : ∃ F, HankelProfile 1 (Y 0) F)
    (hl : 0 < l) (hu : ∀ n ∈ A, ∀ x, l ≤ n.n x ∧ n.n x ≤ u) (he : Escapes A)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hp : ∀ n ∈ A, Sobolev (5/2) R n ∨ C11 M n)
    (hk : IsCompact Z) (hz : ∀ z ∈ Z, z.2 ≠ 0) :
    ∃ (S : ℝ) (D : Operators), 5 ≤ S ∧ (∀ z ∈ Z, ‖z.1‖+2 ≤ S) ∧ OnGramFamily A Z D S := by
  have h := lemma_4_7 o c hj p z f t lo speed lap spec hankel hl hu he hM hR hp hk hz
  obtain ⟨S,D,_,hs,hu',_,gram,_⟩ := h.joint hk hz
  exact ⟨S,D,hs,hu',gram⟩

#print axioms MeasuredFamily.joint
#print axioms lemma_4_6_physical
end Helmholtz.Nontrapping.ShellGain.Measured
end
