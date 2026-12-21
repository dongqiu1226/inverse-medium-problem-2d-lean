import FinishDLongExact

/-! Select the exact product operator by its kernel. Uniqueness
prevents the angular Gram representatives or the requested order
from changing this operator. Uniformity is tested against arbitrary
selectors of the two nearby media, even within each reference chart. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set Filter MeasureTheory Causal Elliptic LongChain
open scoped Real Topology Classical
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators)
open Helmholtz.HourD.Flight (regularized)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap (Physics weight_uniform)
open Helmholtz.ShortSymbol (Symbol)

variable {S : Set Medium} {G G' : Set Arc.Coeff} {c u τ T a b S₀ K k₀ d A γ : ℝ}
    {χ ω α : ℝ → ℝ} {M N : ℕ} {μ : Measure Plane} [IsProbabilityMeasure μ]
    {D : Operators} {Y : Radial.Profile} {l : Plane → ℝ}

def measuredOp (D : Operators) (S a b h : ℝ) (χ : ℝ → ℝ)
    (l : Plane → ℝ) (B : Symbol) {v v' : Plane → ℝ} (w : Weights v) (z : Weights v') : Op :=
  if e : ∃ Q, ProductAt D S a b h χ l B w z Q then e.choose else 0

theorem measured_eq {h : ℝ} {B : Symbol} {v v' : Plane → ℝ} {w : Weights v}
    {z : Weights v'} {Q : Op} (H : ProductAt D S₀ a b h χ l B w z Q) :
    measuredOp D S₀ a b h χ l B w z = Q := by
  have e : ∃ Q, ProductAt D S₀ a b h χ l B w z Q := ⟨Q,H⟩
  rw [measuredOp,dif_pos e]
  exact rep_unique e.choose_spec.acts H.acts

variable (p : Arc.Plan S G μ c u 2 τ T (strongRequirement T c u) χ M N)

def spectralStep (D : Operators) (S₀ a b : ℝ) (ω α : ℝ → ℝ) (l : Plane → ℝ) (γ : ℝ)
    (j : Fin M) (i : Subtype (nearClass S p.δ)) (h C : ℝ) (k : ℕ) :=
  let m := Arc.leftAt μ i
  let n := Arc.rightAt μ i
  Nonempty (Weights (m h)) ∧ Nonempty (Weights (n h)) ∧
    ∀ (w : Weights (m h)) (z : Weights (n h)) (q : Fin N),
      let B := p.B q
      let Q := measuredOp D S₀ a b h χ l B w z
      ExactBranch D S₀ a b m n B χ ω α l h w z Q ∧
      LongEstimate (p.gauge j) γ h C k (p.P h) (exactLongOp m n B χ ω α l h Q)
        (exactLongK D S₀ a b m n B χ ω α l h w z)

private theorem short_at {m n u v : ℝ → Plane → ℝ} {h : ℝ}
    (hm : m h = u h) (hn : n h = v h) (B : Symbol) :
    Early.restrictedOp m n B B χ ω l h = Early.restrictedOp u v B B χ ω l h ∧
    Early.restrictedKernel m n B χ ω l h = Early.restrictedKernel u v B χ ω l h := by
  have he : P1ShortJoin.integrated (P1S4Actual.restricted m n B B
      χ (fun y => (l y:ℂ)) (cyclic ω)) h = P1ShortJoin.integrated (P1S4Actual.restricted u v
      B B χ (fun y => (l y:ℂ)) (cyclic ω)) h := by
    funext x
    simp only [P1ShortJoin.integrated, P1S4Actual.restricted, P1S4Short.cut, P1S4Actual.twist,
      P1S4Actual.core, hm, hn]
  refine ⟨congrArg (fun K => if H : ∃ A, P1S4Actual.All A K then H.choose else 0) he, ?_⟩
  funext x y
  exact congrFun he (x,y)

private theorem part_at {m n u v : ℝ → Plane → ℝ} {h : ℝ}
    (hm : m h = u h) (hn : n h = v h) (B J L R : Symbol) :
    timePart m n B J L R χ ω α l T h = timePart u v B J L R χ ω α l T h := by
  apply congrArg₂ (kernel h T ω α l)
  · funext t x y
    simp only [fieldKernel, P1S4Actual.physical, P1S4Resolvent.operator, hm]
  · funext t x y
    simp only [fieldKernel, P1S4Actual.physical, P1S4Resolvent.operator, hn]

set_option maxHeartbeats 580000 in
theorem spectral_uniform (ref : StaticConstruction.ReferenceRules)
    (H : Arc.Cohort S G c u A) (hτ : 0 < τ) (ht : τ ≤ Early.earlyTime c u)
    (P : Physics Y G' D S₀ k₀ K d) (hs : 5 ≤ S₀) (hb : TimeGap.Band χ ω a b T)
    (hα : Early.Split ω α τ T) (hl : plateau l (21/16) (23/16))
    (hγ : ∀ j, γ ≤ p.gap j) (fl : Arc.FlightData S G G' μ d)
    (legs : ∀ {m : ℝ → Plane → ℝ}, MediumAt G' (regularized μ G) m d →
      ∃ L : Symbol, SpectralLeg D m χ ω l L S₀ a b T) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i,
      spectralStep p D S₀ a b ω α l γ (p.code i) i h C k := by
  refine common_cost (Q:=fun i => spectralStep p D S₀ a b ω α l γ (p.code i) i)
    (Arc.split_indices p.code (spectralStep p D S₀ a b ω α l γ) ?_)
  intro j σ
  obtain ⟨⟨m₀⟩,⟨n₀⟩⟩ := p.moving fl σ
  obtain ⟨L,X⟩ := legs m₀
  obtain ⟨R,Z⟩ := legs n₀
  obtain ⟨x⟩ := X.exit
  obtain ⟨y⟩ := Z.exit
  obtain ⟨V,hv⟩ := time_path p ref H hτ ht P hs hb hα hl.1 (mask_zero hl)
    (hγ j) σ m₀ n₀ x y X.fits.1 Z.fits.1
  obtain ⟨_,_,_,_,hm⟩ := weight_uniform m₀.motion.smooth
  obtain ⟨_,_,_,_,hn⟩ := weight_uniform n₀.motion.smooth
  refine ⟨V+1,?_⟩
  intro k
  have hinside (q : Fin N) : Inside 2 (p.B q) :=
    fun x hx => (p.cover.inside q x hx).trans (by norm_num)
  have hpath := fun q : Fin N => exact_path P hb m₀ n₀ X Z (Early.fits p hs q)
    (hinside q) hl hα.smooth (k+1)
  filter_upwards [hv (k+1),hm,hn,small_schur,eventually_all.mpr hpath]
    with h ht' hm' hn' hscale hex C hC
  refine ⟨hm'.2.1,hn'.2.1,?_⟩
  intro w z q
  obtain ⟨Q,hQ,he⟩ := hex q w z
  -- The sampled and unsampled coefficient paths evaluate to the same
  -- pair at h. The two exact kernels and their operators use only this pair.
  let i := p.chooseAt σ h
  change ExactBranch D S₀ a b (Arc.leftAt μ i) (Arc.rightAt μ i) (p.B q)
      χ ω α l h w z (measuredOp D S₀ a b h χ l (p.B q) w z) ∧
    LongEstimate (p.gauge j) γ h C k (p.P h)
      (exactLongOp (Arc.leftAt μ i) (Arc.rightAt μ i) (p.B q) χ ω α l h
        (measuredOp D S₀ a b h χ l (p.B q) w z))
      (exactLongK D S₀ a b (Arc.leftAt μ i) (Arc.rightAt μ i) (p.B q) χ ω α l h w z)
  let m := fun r => Arc.leftAt μ (p.chooseAt σ r) r
  let n := fun r => Arc.rightAt μ (p.chooseAt σ r) r
  have hm₁ : Arc.leftAt μ i h = m h := rfl
  have hn₁ : Arc.rightAt μ i h = n h := rfl
  have hmeas : measuredOp D S₀ a b h χ l (p.B q) w z = Q := measured_eq hQ.full
  rw [hmeas]
  obtain ⟨ho,hk⟩ := short_at (χ:=χ) (ω:=shortWeight ω α) (l:=l) hm₁ hn₁ (p.B q)
  have hmop : exactLongOp (Arc.leftAt μ i) (Arc.rightAt μ i) (p.B q) χ ω α l h Q =
      exactLongOp m n (p.B q) χ ω α l h Q := by
    unfold exactLongOp
    rw [ho]
  have hmk : exactLongK D S₀ a b (Arc.leftAt μ i) (Arc.rightAt μ i) (p.B q) χ ω α l h w z =
      exactLongK D S₀ a b m n (p.B q) χ ω α l h w z := by
    funext x y
    unfold exactLongK
    rw [hk]
  have htime := part_at (χ:=χ) (ω:=ω) (α:=α) (l:=l) (T:=T) hm₁ hn₁ (p.B q) (p.B q) L R
  have hbranch : ExactBranch D S₀ a b (Arc.leftAt μ i) (Arc.rightAt μ i)
      (p.B q) χ ω α l h w z Q :=
    ⟨hQ.full,by rw [ho,hk]; exact hQ.short,
      by rw [hmop,hmk]; exact hQ.action,
      by rw [hmk]; exact hQ.continuous,
      by rw [hmk]; exact hQ.support⟩
  exact ⟨hbranch,(ht' V le_rfl q).transfer hscale.1 hscale.2.1 hscale.2.2 (p.norm h) hC
    hbranch.action hbranch.continuous.measurable hbranch.support (by
      rw [hmk,htime]
      exact he)⟩

end Helmholtz.Nontrapping.ShellGain.Late
end
