import FinishCrossStaticProfile
import FinishCrossStaticComplexKernel
import NextD1Motion

/-! main.tex 952–1028, class C.
§4.4. Build both motions and the calculus before choosing the time
threshold. The same threshold works for arbitrary complex input cutoffs
or a real multiplier on the two input legs. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early.CutoffExtension
open MeasureTheory Set Filter
open scoped ContDiff Topology Real
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (Op Smoothing LimitUniqueness ShortInput)
open Helmholtz.ShortSymbol (Symbol UniformDerivatives)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Actual (Pure restricted quantization)
open Helmholtz.P1ShortJoin (integrated)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.ShellGain.Measured
open Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram
open Helmholtz.StaticConstruction.Standard
open Helmholtz.Concentration.Shortening.Rounding.Coarse (LinearPeano)
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 1600

variable {Q : Quantizer} {B J E F : CSymbol} {m n : ℝ → Plane → ℝ}
    {χ a «ω» α : ℝ → ℝ} {L : Plane → ℝ} {r R η T : ℝ}

def commonInput (m n : ℝ → Plane → ℝ) (B J : CSymbol) (χ a : ℝ → ℝ)
    (L : Plane → ℝ) (h : ℝ) (i j : Bool) (x y : Plane) :=
  integrated (restricted m n (part B i) (part J j) χ (fun z => (L z:ℂ)) (cyclic a)) h (x,y)

def generalOp (m n : ℝ → Plane → ℝ) (B J E F : CSymbol) (χ a : ℝ → ℝ)
    (h : ℝ) (i j k l : Bool) :=
  Late.partOp m n (part B i) (part J j) (part E k) (part F l) χ a h

def generalKernel (m n : ℝ → Plane → ℝ) (B J E F : CSymbol) (χ a : ℝ → ℝ)
    (T h : ℝ) (i j k l : Bool) :=
  Late.partK m n (part B i) (part J j) (part E k) (part F l) χ a T h

def rightOp (m n : ℝ → Plane → ℝ) (B J : CSymbol) (χ a : ℝ → ℝ)
    (L : Plane → ℝ) (h : ℝ) (i j : Bool) :=
  restrictedOp m n (part B i) (part J j) χ a L h

def leadingOp (m n : ℝ → Plane → ℝ) (B J : CSymbol) (χ : ℝ → ℝ)
    (L : Plane → ℝ) (h : ℝ) (i j : Bool) :=
  quantization (maskSq L) h (component (m h) (n h) B J χ i j)

def Conclusion (m n : ℝ → Plane → ℝ) (B J E F : CSymbol) (χ a : ℝ → ℝ)
    (L : Plane → ℝ) (T : ℝ) :=
  let u := fun h => combine (generalOp m n B J E F χ a h)
  let v := fun h => outputs (rightOp m n B J χ a L h)
  let p := fun h => outputs (leadingOp m n B J χ L h)
  let s := fun h => symbol (m h) (n h) B J χ
  Acts u (fun h => piece h T a (row m B E χ h) (row n J F χ h)) ∧
  Acts v (fun h => piece h T a (masked m B χ L h) (masked n J χ L h)) ∧
  ShortInput u v p ∧
  (∀ᶠ h in 𝓝[>] (0:ℝ), Reads (s h) h (maskSq L) (p h) ∧ Coarea (m h) (n h) B J χ) ∧
  (∀ i, UniformDerivatives (fun h => part (s h) i)) ∧
  ∃ S : Set (Plane × Plane), IsCompact S ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ξ, (x,ξ) ∉ S → s h x ξ = 0

def Parts (m n : ℝ → Plane → ℝ) (B J E F : CSymbol) (χ a : ℝ → ℝ)
    (L : Plane → ℝ) (T : ℝ) :=
  ∀ i j k l, BothInputs m n χ a T (part B i) (part J j) (part E k) (part F l) L

theorem Parts.general (p : Parts m n B J E F χ a L T) :
    Acts (fun h => combine (generalOp m n B J E F χ a h))
      (fun h => combine (generalKernel m n B J E F χ a T h)) := by
  apply act_full
  intro i j k l
  have q := p i j k l
  refine ⟨?_,q.2.2.2.2.mono fun _ v => v.1⟩
  simpa only [Bound,mul_one,generalOp,Late.partOp] using q.1.2.2.2.1

theorem Parts.spatial (p : Parts m n B J E F χ a L T) :
    Acts (fun h => outputs (rightOp m n B J χ a L h))
      (fun h => outputs (commonInput m n B J χ a L h)) := by
  apply act_outputs
  intro i j
  have q := p i j false false
  refine ⟨?_,q.2.2.2.2.mono fun _ v => v.2.1⟩
  simpa only [Bound,mul_one,rightOp] using q.2.2.2.1

theorem Parts.compact (p : Parts m n B J E F χ a L T) :
    ∃ S : Set (Plane × Plane), IsCompact S ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i j x ξ, (x,ξ) ∉ S →
        component (m h) (n h) B J χ i j x ξ = 0 := by
  choose s hs hv using fun i j => (p i j false false).1.2.2.1
  refine ⟨⋃ i, ⋃ j, s i j,isCompact_iUnion fun i => isCompact_iUnion (hs i),?_⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hv i)] with h hu i j x ξ hz
  exact hu i j x ξ (fun he => hz (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,he⟩⟩))

theorem Parts.result (p : Parts m n B J E F χ a L T)
    (hm : Smoothing m) (hn : Smoothing n) (H : Profile χ)
    (hb : CPure B) (hj : CPure J) (he : CPure E) (hf : CPure F)
    (hl : Continuous L) (ha : Continuous a) (hsup : ∀ t, a t ≠ 0 → |t| ≤ T) :
    Conclusion m n B J E F χ a L T := by
  obtain ⟨S,hS,hs⟩ := p.compact
  have jets (i j) : UniformDerivatives (fun h => component (m h) (n h) B J χ i j) :=
    (p i j false false).1.2.1
  refine ⟨⟨p.general.1,?_⟩,⟨p.spatial.1,?_⟩,⟨?_,?_⟩,?_,coordinates
    (p:=fun h => component (m h) (n h) B J χ) jets,S,hS,?_⟩
  · filter_upwards [phase_piece hm hn H hb hj he hf ha T,p.general.2] with h hv hact
    rw [hv]
    exact hact
  · filter_upwards [spatial_piece hm hn H hb hj hl ha hsup,p.spatial.2] with h hv hact
    rw [hv]
    exact hact
  · simpa only [Bound,mul_one] using p.general.1
  · intro ν hν hu
    exact error_outputs (U:=rightOp m n B J χ a L) (A:=leadingOp m n B J χ L)
      (w:=fun h => h^ν) (fun i j => (p i j false false).1.2.2.2.2 ν hν hu)
  · have ho (i j) : ∀ᶠ h in 𝓝[>] (0:ℝ),
        Reads (lift (component (m h) (n h) B J χ i j)) h (maskSq L)
          (leadingOp m n B J χ L h i j) := by
      obtain ⟨C,hC,hj⟩ := jets i j 0
      filter_upwards [self_mem_nhdsWithin,hs,hj,(p i j false false).2.2.2.2]
        with h hh h₁ h₂ h₃
      exact real_reads hh hS (h₁ i j) (fun x => continuous_iff_continuousAt.mpr fun ξ =>
        (h₂ x ξ).1.continuousAt) h₃.2.2
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (ho i),
      eventually_all.mpr fun i => eventually_all.mpr fun j => (p i j false false).1.1]
        with h hu hv
    exact ⟨read_outputs (a:=fun i j => lift (component (m h) (n h) B J χ i j))
      (Q:=leadingOp m n B J χ L h) hu,coarea hv⟩
  filter_upwards [hs] with h hu x ξ hx
  simp [symbol,outputs,lift,ComplexGram.splice,fun i j => hu i j x ξ hx]

theorem real_case (ordinary : Fixed.Euclidean.Rules Q) (peano : LinearPeano)
    (hm : Smoothing m) (um : LimitUniqueness m) (hn : Smoothing n) (un : LimitUniqueness n)
    {b d : Symbol} (hw : P1S4Regular.Cutoffs b d χ r R η) (hp : tsupport χ ⊆ Ioi 0)
    (clock : TimeGap.Clock «ω» T) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α → (∀ t, |t| ≤ τ → α t = 1) →
      (∀ t, 2*τ ≤ |t| → α t = 0) →
      ∀ e f : Symbol, Pure e → Pure f → ∀ L : Plane → ℝ,
      Continuous L → HasCompactSupport L → BothInputs m n χ (shortWeight «ω» α) T b d e f L := by
  obtain ⟨_,hl,hb,hf,ht,hg⟩ := ordinary.reduce
  obtain ⟨M⟩ := Arc.motion_of_smooth peano hm um
  obtain ⟨N⟩ := Arc.motion_of_smooth peano hn un
  exact lemma_4_4 (Fixed.rules hl hb hf ht hg).reference.calculus M N hw hp clock

theorem lemma_4_4_complex (ordinary : Fixed.Euclidean.Rules Q) (peano : LinearPeano)
    (hm : Smoothing m) (um : LimitUniqueness m) (hn : Smoothing n) (un : LimitUniqueness n)
    (hχ : Profile χ) (clock : TimeGap.Clock «ω» T) (hr : 0 < r) (hR : 0 < R) (hη : 0 < η)
    (hb : Annulus r R B) (hj : Annulus r R J) (ha : Angle B J η) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α → (∀ t, |t| ≤ τ → α t = 1) →
      (∀ t, 2*τ ≤ |t| → α t = 0) →
      ∀ E F : CSymbol, CPure E → CPure F → ∀ L : Plane → ℝ,
      Continuous L → HasCompactSupport L →
      Conclusion m n B J E F χ (shortWeight «ω» α) L T := by
  have hw (i j) := (aperture_box hχ hr hR hη (hb.part_mask i) (hj.part_mask j)
    (ha.parts i j)).1
  choose t ht ht' using fun i j =>
    real_case ordinary peano hm um hn un (hw i j) hχ.positive clock
  let τ₀ := min (min (t false false) (t false true)) (min (t true false) (t true true))
  have hp : 0 < τ₀ := lt_min (lt_min (ht _ _) (ht _ _)) (lt_min (ht _ _) (ht _ _))
  have hle : ∀ i j, τ₀ ≤ t i j := four_min t
  refine ⟨τ₀,hp,?_⟩
  intro τ hτ hτ' α hα h₁ h₂ E F he hf L hl hk
  have hs (t) (ht : shortWeight «ω» α t ≠ 0) : |t| ≤ T := by
    by_contra! h
    exact ht (by simp [shortWeight,clock.stop _ h.le])
  refine Parts.result ?_ hm hn hχ hb.1 hj.1 he hf hl
    (hα.continuous.mul (clock.smooth.continuous.pow 2)) hs
  intro i j k l
  exact ht' i j τ hτ (hτ'.trans (hle i j)) α hα h₁ h₂ _ _ (pure_component he k)
    (pure_component hf l) L hl hk

#print axioms Parts.general
#print axioms Parts.spatial
#print axioms Parts.compact
#print axioms Parts.result
#print axioms real_case
#print axioms lemma_4_4_complex
end Helmholtz.Nontrapping.ShellGain.Early.CutoffExtension
end
