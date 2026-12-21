import FinishDComplexRows

/-! Complex-valued smooth symbols in the cross estimate. The short
kernel is the sesquilinear extension in the pairs (B,J), (E,F).
The full kernel is computed directly on the complex angular rows. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram
open Filter Set MeasureTheory
open scoped Real ContDiff Topology
open Helmholtz.HourD (Operators)
open Helmholtz.Data (Medium)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Actual (near)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Paper.SmoothRows (smoothAt)
open TimeGap (observed)
open Late (GramAt partOp partK)
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 2048

variable {B J E F : CSymbol} {χ «ω» α : ℝ → ℝ} {S a b T h C r R η : ℝ}
    {D : Operators} {m n : ℝ → Plane → ℝ} {p : Phase}
    {A : Set Medium} {Z : Set Phase}

def part (B : CSymbol) : Bool → Symbol
  | false => rePart B
  | true => imPart B

def Annulus (r R : ℝ) (B : CSymbol) :=
  CPure B ∧ ∀ x ξ, B x ξ ≠ 0 → ‖ξ‖ ∈ Icc r R

def Angle (B J : CSymbol) (η : ℝ) :=
  ∀ x ξ ζ, B x ξ ≠ 0 → J x ζ ≠ 0 → η ≤ ‖unitDir ξ + unitDir ζ‖

theorem parent (i : Bool) {x ξ : Plane} (h : part B i x ξ ≠ 0) : B x ξ ≠ 0 := by
  intro e
  cases i <;> exact h (by simp [part,rePart,imPart,e])

theorem Annulus.part_mask (hb : Annulus r R B) (i : Bool) : RingMask r R (part B i) := by
  refine ⟨?_,fun x ξ he => hb.2 x ξ (parent i he)⟩
  cases i
  · exact hb.1.rePart
  exact hb.1.imPart

theorem part_near (h : cNear B p η) (i : Bool) : near (part B i) p η := by
  cases i
  · exact h.rePart
  exact h.imPart

theorem Angle.parts (ha : Angle B J η) (i j : Bool) : Aperture (part B i) (part J j) η :=
  fun x ξ ζ hx hy => ha x ξ ζ (parent i hx) (parent j hy)

def combine {V : Type*} [Sub V] [SMul ℂ V] (Q : Bool → Bool → Bool → Bool → V) : V :=
  let d := fun i j k => splice Complex.I (Q i j k false) (Q i j k true)
  let e := fun i j => splice Complex.I (d i j false) (d i j true)
  let f := fun i => splice (-Complex.I) (e i false) (e i true)
  splice (-Complex.I) (f false) (f true)

def cost (C : ℝ) :=
  let c := C+C
  let d := c+c
  let e := d+d
  e+e

theorem four_slots (u v x y : Bool → ResolvingRows)
    (Q : Bool → Bool → Bool → Bool → LongChain.Op)
    (K : Bool → Bool → Bool → Bool → SpatialKernel)
    (bound : ∀ i j k l, Entry a b h C χ (u i,v j) (x k,y l) (Q i j k l) (K i j k l)) :
    Entry a b h (cost C) χ (rowJoin (u false) (u true),rowJoin (v false) (v true))
      (rowJoin (x false) (x true),rowJoin (y false) (y true)) (combine Q) (combine K) := by
  have d := fun i j k => (bound i j k false).right (bound i j k true) second
  have e := fun i j => (d i j false).right (d i j true) first
  have f := fun i => (e i false).left (e i true) second
  exact (f false).left (f true) first

theorem from_real {U V W X : Symbol}
    (hg : GramAt m n D S a b T U V W X χ «ω» α h C)
    (w : Weights (m h)) (z : Weights (n h)) :
    Entry a b h C χ (Causal.observedPair D S h U V w z) (Causal.observedPair D S h W X w z)
      (partOp m n U V W X χ (shortWeight «ω» α) h)
      (partK m n U V W X χ (shortWeight «ω» α) T h) := by
  obtain ⟨M,N,hm,hn,ho,hi,hg,hk,hb⟩ := hg.2.2 w z
  refine ⟨⟨M,hm,ho⟩,⟨N,hn,hi⟩,?_,?_⟩
  · simpa only [sub_sub_cancel] using subtract_kernel hg hk
  let P := gramOperator h M N
  let Q := partOp m n U V W X χ (shortWeight «ω» α) h
  have hl := (norm_sub_le P (P-Q)).trans hb
  rwa [sub_sub_cancel] at hl

def AtScale (m n : ℝ → Plane → ℝ) (D : Operators) (S a b T : ℝ)
    (B J E F : CSymbol) (χ «ω» α : ℝ → ℝ) (h C : ℝ) :=
  Nonempty (Weights (m h)) ∧ Nonempty (Weights (n h)) ∧
  ∀ (w : Weights (m h)) (z : Weights (n h)),
    Estimate a b h C χ (cObservedPair D S h B J w z) (cObservedPair D S h E F w z)
      (combine fun i j k l => partOp m n (part B i) (part J j) (part E k) (part F l)
        χ (shortWeight «ω» α) h)
      (combine fun i j k l => partK m n (part B i) (part J j) (part E k) (part F l)
        χ (shortWeight «ω» α) T h)

theorem at_scale (hh : 0 < h) (bounds : ∀ i j k l,
    GramAt m n D S a b T (part B i) (part J j) (part E k) (part F l) χ «ω» α h C) :
    AtScale m n D S a b T B J E F χ «ω» α h (price (cost C)) := by
  have b₀ := bounds false false false false
  refine ⟨b₀.1,b₀.2.1,?_⟩
  intro w z
  have e := four_slots (fun i => observed w h (D.V (m h)) S (part B i))
    (fun i => observed z h (D.V (n h)) S (part J i))
    (fun i => observed w h (D.V (m h)) S (part E i))
    (fun i => observed z h (D.V (n h)) S (part F i))
    (fun i j k l => partOp m n (part B i) (part J j) (part E k) (part F l) χ (shortWeight «ω» α) h)
    (fun i j k l => partK m n (part B i) (part J j) (part E k) (part F l) χ (shortWeight «ω» α) T h)
    (a:=a) (b:=b) (h:=h) (C:=C) (χ:=χ) (fun i j k l => from_real (bounds i j k l) w z)
  exact e.estimate hh

/-- The same energy window, time cutoff, phase radius and physical
operators as for real symbols. Take the common small-h interval before
the choice of the two media. -/
theorem lemma_4_6_complex (family : OnGramFamily A Z D S) (hp : Profile χ)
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
        AtScale (smoothAt Arc.stencilLaw v.n) (smoothAt Arc.stencilLaw w.n)
          D S a b T B J E F χ «ω» α h C := by
  obtain ⟨a,b,T,τ,s,«ω»,ha,hb,hE,hω,ht,hs,hg⟩ := family χ hp r R η hr hR hη
  refine ⟨a,b,T,τ,s,«ω»,ha,hb,hE,hω,ht,hs,?_⟩
  intro p h₁ p' h₂ q h₃ q' h₄ B J E F hB hJ hE hF nB nJ nE nF hu hv α hα hz hsupp
  let I := Bool × Bool × Bool × Bool
  have partials := fun i : I =>
    hg p h₁ p' h₂ q h₃ q' h₄ _ _ _ _ (hB.part_mask i.1) (hJ.part_mask i.2.1)
      (hE.part_mask i.2.2.1) (hF.part_mask i.2.2.2)
      (part_near nB _) (part_near nJ _) (part_near nE _) (part_near nF _)
      (hu.parts _ _) (hv.parts _ _) α hα hz hsupp
  choose C t hc ht he using partials
  obtain ⟨L,hL⟩ := (Set.finite_range C).bddAbove
  have hl : 0 < L := (hc (false,false,false,false)).trans_le (hL ⟨(false,false,false,false),rfl⟩)
  have hsmall : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, h < t i :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (ht i))
  obtain ⟨h₀,hh,hz⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  refine ⟨price (cost L),h₀,?_,hh,?_⟩
  · simp only [price,cost]
    positivity
  intro h hpos v hv w hw
  apply at_scale (C:=L) hpos.1
  intro i j k l
  exact Late.GramAt.mono hpos.1 (show C (i,j,k,l) ≤ L from hL ⟨(i,j,k,l),rfl⟩)
    (he (i,j,k,l) h ⟨hpos.1,hz hpos (i,j,k,l)⟩ v hv w hw)

#print axioms at_scale
#print axioms lemma_4_6_complex
end Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram
end
