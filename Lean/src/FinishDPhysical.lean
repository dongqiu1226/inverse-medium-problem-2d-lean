import FinishDComplex

/-! Recover both measurement operators for the literal left-quantized
fields of (gram), with the same energy measure as (product). Use the
same regularized medium and synthesis as in Lemmas 4.7 and 4.8.
Changing the representative at E ≤ 0 is harmless because χ vanishes. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram
open Set MeasureTheory Filter
open scoped Real Topology ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open TimeGap (Energy Physics)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators positive_rows)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.Paper.SmoothRows (smoothAt)
open Late (partOp partK)
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 2048

variable {B J E F : CSymbol} {χ «ω» α : ℝ → ℝ} {S a b T h C r R η : ℝ}
    {D : Operators} {m n : ℝ → Plane → ℝ} {p q : Arc.Coeff}
    {A : Set Medium} {Z : Set Phase} {U G : Set Arc.Coeff}
    {Y : Radial.Profile} {l u L k₀ K d : ℝ}

def direct (D : Operators) (p q : Arc.Coeff) (S h : ℝ) (B J : CSymbol) : FieldPair :=
  (paperRow S h B p (D.r p),paperRow S h J q (D.r q))

def Matches (V W : FieldPair) :=
  ∀ E : ℝ, 0 < E → ∀ x, V.1 E x = W.1 E x ∧ V.2 E x = W.2 E x

theorem matches_direct (P : Physics Y U D S k₀ K d)
    (hp : p ∈ U) (hq : q ∈ U) (he : Eligible d p) (he' : Eligible d q)
    (hh : 0 < h) (hB : cFits S B) (hJ : cFits S J) (w : Weights p) (z : Weights q) :
    Matches (cObservedPair D S h B J w z) (direct D p q S h B J) := by
  have hu := positive_rows P.classical P.lower P.radius P.cuts hp he
  have hv := positive_rows P.classical P.lower P.radius P.cuts hq he'
  exact fun _ hE x => ⟨cObserved_eq P.cuts hp w hB hh he.1.continuous hu hE x,
    cObserved_eq P.cuts hq z hJ hh he'.1.continuous hv hE x⟩

variable {V W X Y' : FieldPair} {Q : LongChain.Op} {L' : SpatialKernel}

theorem Matches.rows (hv : Matches V W) (hc : Energy χ a b)
    {M : Signal →L[ℂ] BandData a b} (hm : measuresRows χ V M) : measuresRows χ W M := by
  obtain ⟨Z,hr,hz⟩ := hm
  refine ⟨Z,hr,?_⟩
  intro x
  filter_upwards [hz x] with e he
  rw [he]
  by_cases hp : 0 < e
  · simp only [bandProfile,(hv e hp x).1,(hv e hp x).2]
  have hz' : χ e = 0 := by
    by_contra hn
    exact hp (hc.profile.positive (subset_tsupport χ hn))
  simp [bandProfile,hz']

theorem Matches.kernel (hv : Matches V W) (hx : Matches X Y') (hc : Energy χ a b) :
    productKernel a b h χ V X = productKernel a b h χ W Y' := by
  funext x y
  rw [product_positive hc,product_positive hc]
  apply congrArg ((h:ℂ)^2 * ·)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro e he
  have hp : 0 < e := he
  simp only [energyFiber,(hv e hp x).1,(hv e hp x).2,(hx e hp y).1,(hx e hp y).2]

theorem Estimate.replace (hx : Estimate a b h C χ V X Q L')
    (hc : Energy χ a b) (hv : Matches V W) (hy : Matches X Y') :
    Estimate a b h C χ W Y' Q L' := by
  obtain ⟨M,N,hr,hs,hm,hn,hg,hk,hb⟩ := hx
  have eq := hv.kernel (h:=h) hy hc
  rw [eq] at hg hk
  exact ⟨M,N,hv.rows hc hr,hy.rows hc hs,hm,hn,hg,hk,hb⟩

def PhysicalAt (m n : ℝ → Plane → ℝ) (D : Operators) (S a b T : ℝ)
    (B J E F : CSymbol) (χ «ω» α : ℝ → ℝ) (h C : ℝ) :=
  Estimate a b h C χ (direct D (m h) (n h) S h B J) (direct D (m h) (n h) S h E F)
    (combine fun i j k t => partOp m n (part B i) (part J j) (part E k) (part F t)
      χ (shortWeight «ω» α) h)
    (combine fun i j k t => partK m n (part B i) (part J j) (part E k) (part F t)
      χ (shortWeight «ω» α) T h)

theorem AtScale.physical (hf : AtScale m n D S a b T B J E F χ «ω» α h C)
    (P : Physics Y U D S k₀ K d) (hm : m h ∈ U) (hn : n h ∈ U)
    (he : Eligible d (m h)) (he' : Eligible d (n h)) (hh : 0 < h)
    (hc : Energy χ a b) (hB : cFits S B) (hJ : cFits S J) (hE : cFits S E) (hF : cFits S F) :
    PhysicalAt m n D S a b T B J E F χ «ω» α h C := by
  obtain ⟨⟨w⟩,⟨z⟩,hb⟩ := hf
  exact Estimate.replace (hb w z) hc (matches_direct P hm hn he he' hh hB hJ w z)
    (matches_direct P hm hn he he' hh hE hF w z)

theorem lemma_4_6_paper (family : OnGramFamily A Z D S)
    (ex : Arc.Experiment A G U Arc.stencilLaw Y D l u L S K k₀ d)
    (hZ : ∀ z ∈ Z, ‖z.1‖+2 ≤ S) (hp : Profile χ)
    (hr : 0 < r) (hR : 0 < R) (hη : 0 < η) :
    ∃ (a b T τ s : ℝ) («ω» : ℝ → ℝ), 0 < a ∧ a < b ∧ TimeGap.Energy χ a b ∧
      TimeGap.Clock «ω» T ∧ 0 < τ ∧ 0 < s ∧
      ∀ p ∈ Z, ∀ p' ∈ Z, ∀ q ∈ Z, ∀ q' ∈ Z,
      ∀ B J E F : CSymbol,
      Annulus r R B → Annulus r R J → Annulus r R E → Annulus r R F →
      cNear B p s → cNear J p' s → cNear E q s → cNear F q' s →
      Angle B J η → Angle E F η →
      ∀ α : ℝ → ℝ, ContDiff ℝ 1 α → α 0 = 1 → (∀ t, α t ≠ 0 → |t| ≤ 2*π*τ) →
      ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h ∈ Ioo 0 h₀, ∀ v ∈ A, ∀ w ∈ A,
        PhysicalAt (smoothAt Arc.stencilLaw v.n) (smoothAt Arc.stencilLaw w.n)
          D S a b T B J E F χ «ω» α h C := by
  obtain ⟨a,b,T,τ,s,«ω»,ha,hb,hχ,hω,ht,hs,hg⟩ := lemma_4_6_complex family hp hr hR hη
  obtain ⟨δ,hδ,hmember⟩ := ex.flight.member
  refine ⟨a,b,T,τ,min s 1,«ω»,ha,hb,hχ,hω,ht,lt_min hs one_pos,?_⟩
  intro p h₁ p' h₂ q h₃ q' h₄ B J E F hB hJ hE hF nB nJ nE nF hu hv α hα hz hsupp
  obtain ⟨C,t,hc,hpos,H⟩ := hg p h₁ p' h₂ q h₃ q' h₄ B J E F hB hJ hE hF
    (fun _ hx => (nB _ hx).trans (min_le_left _ _))
    (fun _ hx => (nJ _ hx).trans (min_le_left _ _))
    (fun _ hx => (nE _ hx).trans (min_le_left _ _))
    (fun _ hx => (nF _ hx).trans (min_le_left _ _)) hu hv α hα hz hsupp
  refine ⟨C,min t δ,hc,lt_min hpos hδ,?_⟩
  intro h hh v hv w hw
  obtain ⟨ht',hd'⟩ := lt_min_iff.mp hh.2
  have hm := hmember _ ⟨v,hv,rfl⟩ h ⟨hh.1,hd'.le⟩
  have hn := hmember _ ⟨w,hw,rfl⟩ h ⟨hh.1,hd'.le⟩
  exact (H h ⟨hh.1,ht'⟩ v hv w hw).physical ex.physics hm hn
    (ex.flight.floor _ hm) (ex.flight.floor _ hn) hh.1 hχ
    (cFit hB.1 nB (min_le_right _ _) (hZ p h₁))
    (cFit hJ.1 nJ (min_le_right _ _) (hZ p' h₂))
    (cFit hE.1 nE (min_le_right _ _) (hZ q h₃))
    (cFit hF.1 nF (min_le_right _ _) (hZ q' h₄))

#print axioms AtScale.physical
#print axioms lemma_4_6_paper
end Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram
end
