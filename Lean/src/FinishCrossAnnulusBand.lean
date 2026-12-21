import FinishCrossAnnulusRaw

/-! §4.6 (C). On a prescribed I₀ both unweighted measurements,
both weighted measurements, the short operator and the true
long operator are recovered simultaneously. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram
open Set MeasureTheory Filter
open scoped Real Topology ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open TimeGap (Energy Physics observed_positive)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.HourD (Operators positive_rows)
open Helmholtz.Data (Medium)
open Helmholtz.Paper.SmoothRows (smoothAt)
open Late (partOp partK)
set_option maxHeartbeats 530000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {B J E F : CSymbol} {χ «ω» α : ℝ → ℝ} {S a b a' b' T h C r R η : ℝ}
    {D : Operators} {m n : ℝ → Plane → ℝ} {p q : Arc.Coeff}
    {A : Set Medium} {Z : Set Phase} {U G : Set Arc.Coeff}
    {Y : Radial.Profile} {l u L k₀ K d : ℝ}

private theorem paper_positive (P : Physics Y U D S k₀ K d)
    (hp : p ∈ U) (he : Eligible d p) (hh : 0 < h) (hb : cFits S B) (w : Weights p) :
    positiveRows (paperRow S h B p (D.r p)) := by
  have hr := positive_rows P.classical P.lower P.radius P.cuts hp he
  have hu := observed_positive P.cuts hp w hb.1.rePart hh he.1.continuous hr
  have hv := observed_positive P.cuts hp w hb.1.imPart hh he.1.continuous hr
  intro z hz
  have ha : ContinuousAt (fun y : Plane × ℝ => cObserved w h (D.V p) S B y.2 y.1) z :=
    (hu z hz).sub ((continuousAt_const (y:=Complex.I)).smul (hv z hz))
  apply ha.congr
  filter_upwards [continuousAt_snd.eventually (Ioi_mem_nhds hz)] with y hy
  exact cObserved_eq P.cuts hp w hb hh he.1.continuous hr hy _

theorem direct_compact (P : Physics Y U D S k₀ K d)
    (hp : p ∈ U) (hq : q ∈ U) (he : Eligible d p) (he' : Eligible d q)
    (hh : 0 < h) (hB : cFits S B) (hJ : cFits S J) (w : Weights p) (z : Weights q) :
    CompactRows S (direct D p q S h B J) := by
  refine ⟨paper_positive P hp he hh hB w,paper_positive P hq he' hh hJ z,?_⟩
  intro x hx E
  have hz (ξ : Plane) : B x ξ = 0 := by
    have hnot : (x,ξ) ∉ tsupport (Function.uncurry B) := fun ht =>
      (show ¬ ‖x‖+1 ≤ S by linarith) (hB.2 (x,ξ) ht)
    have hxξ := image_eq_zero_of_notMem_tsupport hnot
    exact hxξ
  have hu (y : Plane) : paperLeft h B x y = 0 := by simp [paperLeft,hz]
  change paperRow S h B p (D.r p) E x = 0
  simp only [paperRow,hu,map_zero,zero_smul,integral_zero]

variable {V X : FieldPair} {Q : LongChain.Op} {L' : SpatialKernel}

def RawEstimate (a b h C : ℝ) (χ : ℝ → ℝ) (V X : FieldPair)
    (Q : LongChain.Op) (L' : SpatialKernel) :=
  ∃ M N : Signal →L[ℂ] BandData a b,
    measuresRows χ V M ∧ measuresRows χ X N ∧
    Unweighted χ V M ∧ Unweighted χ X N ∧ ‖M‖ ≤ C*h ∧ ‖N‖ ≤ C*h ∧
    kernelAction (gramOperator h M N) (productKernel a b h χ V X) ∧
    kernelAction (gramOperator h M N - Q) (fun x y => productKernel a b h χ V X x y - L' x y) ∧
    ‖gramOperator h M N‖ + ‖gramOperator h M N - Q‖ ≤ C

theorem Estimate.arbitrary_band (e : Estimate a b h C χ V X Q L')
    (hh : 0 < h) (hv : CompactRows S V) (hx : CompactRows S X)
    (hc : Energy χ a b) (hc' : Energy χ a' b') :
    RawEstimate a' b' h C χ V X Q L' := by
  obtain ⟨M,N,hm,hn,hM,hN,hk,hk',ho⟩ := e
  obtain ⟨M',hm'⟩ := hv.measurement hc'.profile a' b'
  obtain ⟨N',hn'⟩ := hx.measurement hc'.profile a' b'
  have heq : productKernel a b h χ V X = productKernel a' b' h χ V X := by
    funext x y
    rw [product_positive hc,product_positive hc']
  rw [heq] at hk hk'
  have hg := gram_acts hh hm' hn'
  have he : gramOperator h M N = gramOperator h M' N' := Late.rep_unique hk hg
  rw [he] at hk' ho
  exact ⟨M',N',hm',hn',hv.raw hc' hm',hx.raw hc' hn',
    (hv.transfer hc hc' hm hm').trans hM,(hx.transfer hc hc' hn hn').trans hN,hg,hk',ho⟩

def RawAt (m n : ℝ → Plane → ℝ) (D : Operators) (S a b T : ℝ)
    (B J E F : CSymbol) (χ «ω» α : ℝ → ℝ) (h C : ℝ) :=
  RawEstimate a b h C χ (direct D (m h) (n h) S h B J) (direct D (m h) (n h) S h E F)
    (combine fun i j k t => partOp m n (part B i) (part J j) (part E k) (part F t)
      χ (shortWeight «ω» α) h)
    (combine fun i j k t => partK m n (part B i) (part J j) (part E k) (part F t)
      χ (shortWeight «ω» α) T h)

theorem AtScale.raw (hf : AtScale m n D S a b T B J E F χ «ω» α h C)
    (P : Physics Y U D S k₀ K d) (hm : m h ∈ U) (hn : n h ∈ U)
    (he : Eligible d (m h)) (he' : Eligible d (n h)) (hh : 0 < h)
    (hc : Energy χ a b) (hc' : Energy χ a' b')
    (hB : cFits S B) (hJ : cFits S J) (hE : cFits S E) (hF : cFits S F) :
    RawAt m n D S a' b' T B J E F χ «ω» α h C := by
  have ht := hf.physical P hm hn he he' hh hc hB hJ hE hF
  obtain ⟨⟨w⟩,⟨z⟩,_⟩ := hf
  exact Estimate.arbitrary_band ht hh
    (direct_compact P hm hn he he' hh hB hJ w z)
    (direct_compact P hm hn he he' hh hE hF w z) hc hc'

def PrescribedBand (A : Set Medium) (Z : Set Phase) (D : Operators) (S : ℝ) :=
  ∀ a' b' : ℝ, ∀ χ : ℝ → ℝ, Energy χ a' b' →
    ∀ r R η : ℝ, 0 < r → 0 < R → 0 < η →
    ∃ (T τ s : ℝ) («ω» : ℝ → ℝ), TimeGap.Clock «ω» T ∧ 0 < τ ∧ 0 < s ∧
      ∀ p ∈ Z, ∀ p' ∈ Z, ∀ q ∈ Z, ∀ q' ∈ Z,
      ∀ B J E F : CSymbol,
      Annulus r R B → Annulus r R J → Annulus r R E → Annulus r R F →
      cNear B p s → cNear J p' s → cNear E q s → cNear F q' s →
      Angle B J η → Angle E F η →
      ∀ α : ℝ → ℝ, ContDiff ℝ 1 α → α 0 = 1 → (∀ t, α t ≠ 0 → |t| ≤ 2*π*τ) →
      ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h ∈ Ioo 0 h₀, ∀ v ∈ A, ∀ w ∈ A,
        RawAt (smoothAt Arc.stencilLaw v.n) (smoothAt Arc.stencilLaw w.n)
          D S a' b' T B J E F χ «ω» α h C

theorem lemma_4_6_band (family : OnGramFamily A Z D S)
    (ex : Arc.Experiment A G U Arc.stencilLaw Y D l u L S K k₀ d)
    (hZ : ∀ z ∈ Z, ‖z.1‖+2 ≤ S) : PrescribedBand A Z D S := by
  intro a' b' χ hc' r R η hr hR hη
  obtain ⟨a,b,T,τ,s,«ω»,_,_,hχ,hω,ht,hs,hg⟩ :=
    lemma_4_6_complex family hc'.profile hr hR hη
  obtain ⟨δ,hδ,hmember⟩ := ex.flight.member
  refine ⟨T,τ,min s 1,«ω»,hω,ht,lt_min hs one_pos,?_⟩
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
  exact (H h ⟨hh.1,ht'⟩ v hv w hw).raw ex.physics hm hn
    (ex.flight.floor _ hm) (ex.flight.floor _ hn) hh.1 hχ hc'
    (cFit hB.1 nB (min_le_right _ _) (hZ p h₁))
    (cFit hJ.1 nJ (min_le_right _ _) (hZ p' h₂))
    (cFit hE.1 nE (min_le_right _ _) (hZ q h₃))
    (cFit hF.1 nF (min_le_right _ _) (hZ q' h₄))

#print axioms direct_compact
#print axioms Estimate.arbitrary_band
#print axioms AtScale.raw
#print axioms lemma_4_6_band
end Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram
end
