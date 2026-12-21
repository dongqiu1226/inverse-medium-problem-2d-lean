import NextA3Cross
import NextA1Plancherel

/-! main.tex 1086–1094. The two output masks at a common spatial
point may have distinct, even widely separated, momentum centres.
The annulus and angular aperture determine the short time. The support
radius is then common to all reference media and all centres.
Only one leg of each diagonal term needs the no-return argument. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set Filter MeasureTheory
open scoped Real Topology ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.HourD (Operators)
open Helmholtz.HourD.Flight (ClassAt)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Actual (Pure near)
open Helmholtz.P1S4Regular (Cutoffs)
open Helmholtz.P1S4Moving (Calculus)
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening hiding Motion
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.WFA3 (LocalShort)
open Causal (MediumAt observedPair)
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 2048

variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators} {U : ClassAt}
    {m n : ℝ → Plane → ℝ} {χ «ω» α : ℝ → ℝ} {a b S T A d k₀ : ℝ} {B J E F : Symbol}
    {𝒩 : Set Fn} {Z : Set Phase} {C ρ r R η l u L τ s : ℝ}

/-- A physical norm estimate with the kernel of the *exact* remainder.
It is deliberately stated before replacing the full Gram kernel by
the time integral. -/
def GramAt (m n : ℝ → Plane → ℝ) (D : Operators) (S a b T : ℝ)
    (B J E F : Symbol) (χ «ω» α : ℝ → ℝ) (h C : ℝ) :=
    Nonempty (Weights (m h)) ∧ Nonempty (Weights (n h)) ∧
    ∀ (w : Weights (m h)) (z : Weights (n h)),
    let X := observedPair D S h B J w z
    let Y := observedPair D S h E F w z
    let Q := partOp m n B J E F χ (shortWeight «ω» α) h
    let K := partK m n B J E F χ (shortWeight «ω» α) T h
    ∃ M N : Signal →L[ℂ] BandData a b,
      measuresRows χ X M ∧ measuresRows χ Y N ∧ ‖M‖ ≤ C*h ∧ ‖N‖ ≤ C*h ∧
      kernelAction (gramOperator h M N) (productKernel a b h χ X Y) ∧
      kernelAction (gramOperator h M N - Q) (fun x y => productKernel a b h χ X Y x y - K x y) ∧
      ‖gramOperator h M N‖ + ‖gramOperator h M N - Q‖ ≤ C

def GramEstimate (m n : ℝ → Plane → ℝ) (D : Operators) (S a b T : ℝ)
    (B J E F : Symbol) (χ «ω» α : ℝ → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    GramAt m n D S a b T B J E F χ «ω» α h C

theorem GramAt.mono {h c c' : ℝ} (hh : 0 < h) (hc : c ≤ c')
    (H : GramAt m n D S a b T B J E F χ «ω» α h c) :
    GramAt m n D S a b T B J E F χ «ω» α h c' := by
  refine ⟨H.1,H.2.1,?_⟩
  intro w z
  obtain ⟨I,O,hi,ho,hl,hr,hk,hq,hb⟩ := H.2.2 w z
  have hv := mul_le_mul_of_nonneg_right hc hh.le
  exact ⟨I,O,hi,ho,hl.trans hv,hr.trans hv,hk,hq,hb.trans hc⟩

theorem gram_of_diagonal (P : Physics Y G D S k₀ A d) (H : TimeGap.Band χ «ω» a b T)
    (M : MediumAt G U m d) (N : MediumAt G U n d)
    (X : Exit m χ «ω» S T) (V : Exit n χ «ω» S T)
    (hb : Causal.Fits S B) (hj : Causal.Fits S J)
    (he : Causal.Fits S E) (hf : Causal.Fits S F)
    (hout : ∀ c : ℝ, 0 ≤ c → DiagonalEstimate m n B J χ «ω» a b c)
    (hin : ∀ c : ℝ, 0 ≤ c → DiagonalEstimate m n E F χ «ω» a b c)
    (loc : LocalShort m n χ B J τ) (ha : ContDiff ℝ 1 α) (hz : α 0 = 1)
    (ht : ∀ t, α t ≠ 0 → |t| ≤ 2*π*τ) :
    GramEstimate m n D S a b T B J E F χ «ω» α := by
  obtain ⟨L,hL,hl⟩ := measurements P H M N X V hb hj hout
  obtain ⟨R,hR,hr⟩ := measurements P H M N X V he hf hin
  have hα : ContDiff ℝ 1 (shortWeight «ω» α) := ha.mul ((H.smooth.of_le (by simp)).pow 2)
  have h₀ : shortWeight «ω» α 0 = 1 := by simp [shortWeight,hz,H.unit]
  have hs (t : ℝ) (h : shortWeight «ω» α t ≠ 0) : |t| ≤ T := by
    by_contra! h'
    exact h (by simp [shortWeight,H.stop t h'.le])
  have hu (t : ℝ) (h : shortWeight «ω» α t ≠ 0) : |t| ≤ 2*π*τ := by
    apply ht
    intro heq
    exact h (by simp [shortWeight,heq])
  obtain ⟨K,hK,hq⟩ := local_short_operator M.motion.smooth N.motion.smooth H.profile
    hb.1 hj.1 he.1 hf.1 loc hα h₀ hs hu
  let C := max (4*π*L) (max (4*π*R) (2*L*R+K))
  have hL' : 4*π*L ≤ C := le_max_left _ _
  have hR' : 4*π*R ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hK' : 2*L*R+K ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,lt_of_lt_of_le (by positivity) hL',?_⟩
  obtain ⟨_,_,_,_,hw⟩ := weight_uniform M.motion.smooth
  obtain ⟨_,_,_,_,hv⟩ := weight_uniform N.motion.smooth
  filter_upwards [hl,hr,hq,hw,hv,short_action M.motion.smooth N.motion.smooth H.profile
    hb.1 hj.1 he.1 hf.1 hα hs,self_mem_nhdsWithin] with h hl' hr' hq' hw' hv' hact hh
  refine ⟨hw'.2.1,hv'.2.1,?_⟩
  intro w z
  have hp : 0 < h := hh
  obtain ⟨_,_,I,hi,hi'⟩ := hl' w z
  obtain ⟨_,_,J₁,hj₁,hj₁'⟩ := hr' w z
  obtain ⟨Q,hQ,hbQ⟩ := hq'
  have hgram := gram_acts hp hi hj₁
  have hbound : ‖partOp m n B J E F χ (shortWeight «ω» α) h‖ ≤ K := by
    have eq : partOp m n B J E F χ (shortWeight «ω» α) h = Q := rep_unique hact hQ
    rwa [eq]
  refine ⟨I,J₁,hi,hj₁,?_,?_,hgram,subtract_kernel hgram hact,
    (cross_norm hp hL.le hR.le hi hj₁ hgram hi' hj₁' hbound).2.trans hK'⟩
  · exact hi'.trans (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hL' hp.le)
  exact hj₁'.trans (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hR' hp.le)

/-- The angular test is imposed only at common base points. -/
def AngularBox (χ : ℝ → ℝ) (r R η : ℝ) (B J : Symbol) :=
  Cutoffs B J χ r R η ∧ ∀ x ξ, J x ξ ≠ 0 → ‖ξ‖ ≤ R

def NoReturn (𝒩 : Set Fn) (Z : Set Phase) (s τ T : ℝ) :=
  ∀ w ∈ 𝒩, ∀ v : Fn, C1Close v w (2*s) → ContDiff ℝ 1 v →
    ∀ p ∈ Z, ∀ t : ℝ, π*τ ≤ |t| → |t| ≤ T →
    ∀ B : Symbol, near B p s →
      ¬ FlowNear v (2*s) t (tsupport (Function.uncurry B)) (tsupport (Function.uncurry B))

theorem uniform_diagonal (cal : Calculus) (H : TimeGap.Band χ «ω» a b T)
    (M : Motion m) (N : Motion n)
    (hs : 0 < s) (ht : 0 < τ) (away : NoReturn 𝒩 Z s τ T)
    (hm : ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ w ∈ 𝒩, C1Close (m h) w (2*s))
    {p : Phase} (hp : p ∈ Z) (hb : Pure B) (hj : Pure J) (hn : near B p s)
    (loc : LocalShort m n χ B J τ) :
    ∀ c : ℝ, 0 ≤ c → DiagonalEstimate m n B J χ «ω» a b c := by
  have hω : TimeGap.Clock «ω» T := ⟨H.smooth,H.compact,H.unit,H.even,H.length,H.stop⟩
  have dec : KernelDecay m n B J χ T τ := by
    apply kernel_decay cal M N H.profile H.length hs hb hj hn
    filter_upwards [hm] with h hw hd t hτ hT
    obtain ⟨w,hw,hc⟩ := hw
    exact away w hw (m h) hc hd p hp t hτ hT B hn
  exact diagonal_of_decay Early.bilinear M N H.profile hω hb hj ht loc dec a b

/-- The support radius is chosen before the two h-dependent media,
the symbols and the short cutoff. The second leg need not approach
the first or even the same reference. -/
theorem lemma_4_6 (cal : Calculus) (P : Physics Y G D S k₀ A d) (H : TimeGap.Band χ «ω» a b T)
    (hK : compactC1 𝒩) (hflow : ∀ w ∈ 𝒩, CompleteFlow w)
    (hd : ∀ w ∈ 𝒩, ContDiff ℝ 1 w) (hb : ∀ w ∈ 𝒩, Bounds w C)
    (hρ : 1 < ρ) (flat : ∀ w ∈ 𝒩, flatOutside w ρ)
    (pot : ∀ w ∈ 𝒩, LocalPotential w)
    (hz : IsCompact Z) (hx : ∀ z ∈ Z, ‖z.1‖ ≤ ρ) (he : ∀ z ∈ Z, z.2 ≠ 0)
    (hl : 0 < l) (hu : 0 < u) (hL : 0 < L) (hr : 0 < r) (hR : 0 < R) (hη : 0 < η) :
    ∃ τ s : ℝ, 0 < τ ∧ 0 < s ∧
    ∀ m n : ℝ → Plane → ℝ, ∀ U : ClassAt,
    MediumAt G U m d → MediumAt G U n d → Exit m χ «ω» S T → Exit n χ «ω» S T →
    Early.Range m l u L → Early.Range n l u L →
    (∀ᶠ h in 𝓝[>] (0:ℝ), ∃ w ∈ 𝒩, C1Close (m h) w (2*s)) →
    ∀ p ∈ Z, ∀ q ∈ Z, ∀ B J E F : Symbol, Causal.Fits S B → Causal.Fits S J →
    Causal.Fits S E → Causal.Fits S F → near B p s → near E q s →
    AngularBox χ r R η B J → AngularBox χ r R η E F →
    ∀ α : ℝ → ℝ, ContDiff ℝ 1 α → α 0 = 1 → (∀ t, α t ≠ 0 → |t| ≤ 2*π*τ) →
    GramEstimate m n D S a b T B J E F χ «ω» α := by
  let τ := Early.duration l u L r R η / (2*π)
  have ht : 0 < τ := div_pos (Early.duration_pos hl hu hL hr hR hη) (by positivity)
  obtain ⟨d₀,h₀,miss⟩ := family_phase_miss_near hK hflow hd hb hρ flat pot hz hx he
    (mul_pos Real.pi_pos ht) T
  let s := d₀/2
  have hs : 0 < s := half_pos h₀
  have eq : 2*s = d₀ := by unfold s; ring
  have away : NoReturn 𝒩 Z s τ T := by
    intro w hw v hv hd' p hp t hτ hT B hB
    have hsub : tsupport (Function.uncurry B) ⊆ Metric.closedBall p d₀ :=
      fun _ h => Metric.mem_closedBall.mpr ((hB _ h).trans (by linarith))
    rw [eq] at hv ⊢
    exact miss w hw v hv hd' p hp t hτ hT _ _ hsub hsub
  refine ⟨τ,s,ht,hs,?_⟩
  intro m n U M N X V hm hn hc p hp q hq B J E F hB hJ hE hF nb ne bo bi α ha ha₀ hs'
  have out := Early.uniform_local cal M.motion N.motion hl hu hL hm hn H.profile bo.1 bo.2
  have inp := Early.uniform_local cal M.motion N.motion hl hu hL hm hn H.profile bi.1 bi.2
  have ox := uniform_diagonal cal H M.motion N.motion hs ht away hc hp hB.1 hJ.1 nb out
  have ix := uniform_diagonal cal H M.motion N.motion hs ht away hc hq hE.1 hF.1 ne inp
  exact gram_of_diagonal P H M N X V hB hJ hE hF ox ix out ha ha₀ hs'

#print axioms gram_of_diagonal
#print axioms uniform_diagonal
#print axioms lemma_4_6
end Helmholtz.Nontrapping.ShellGain.Late
end
