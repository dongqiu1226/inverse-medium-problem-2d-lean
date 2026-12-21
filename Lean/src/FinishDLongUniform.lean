import FinishDLongBound
import NextA3Diagonal

/-! A fixed reference chart governs an arbitrary sampled trajectory.
For fixed wide inputs the estimates survive selection of the pair
at each h. For the spectral version we will use the same trajectory
argument with the wide inputs chosen by terminal localization. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set Filter MeasureTheory Causal Elliptic LongChain
open scoped Real Topology ContDiff
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators)
open Helmholtz.HourD.Flight (regularized)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap (Physics Exit)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Actual (Pure)

variable {S : Set Medium} {G G' : Set Arc.Coeff} {c u τ T a b S₀ K k₀ d A γ : ℝ}
    {χ «ω» α : ℝ → ℝ} {M N : ℕ} {μ : Measure Plane} [IsProbabilityMeasure μ]
    {D : Operators} {Y : Radial.Profile} {l : Plane → ℝ} {L R : Symbol}

variable (p : Arc.Plan S G μ c u 2 τ T (strongRequirement T c u) χ M N)

def timeStep («ω» α : ℝ → ℝ) (l : Plane → ℝ) (γ : ℝ) (L R : Symbol)
    (j : Fin M) (i : Subtype (nearClass S p.δ)) (h C : ℝ) (k : ℕ) :=
  ∀ q : Fin N, LongEstimate (p.gauge j) γ h C k (p.P h)
    (lateOp (Arc.leftAt μ i) (Arc.rightAt μ i) (p.B q) (p.B q) L R χ «ω» α l h)
    (timePart (Arc.leftAt μ i) (Arc.rightAt μ i) (p.B q) (p.B q) L R χ «ω» α l T h)

private theorem late_at {m n u v : ℝ → Plane → ℝ} {h : ℝ}
    (hm : m h = u h) (hn : n h = v h) (B J L R : Symbol) :
    lateOp m n B J L R χ «ω» α l h = lateOp u v B J L R χ «ω» α l h := by
  have he : P1ShortJoin.integrated (P1S4Actual.two m n B J (TimeGap.trim l L) (TimeGap.trim l R)
      χ (cyclic (longWeight «ω» α))) h = P1ShortJoin.integrated (P1S4Actual.two u v
      B J (TimeGap.trim l L) (TimeGap.trim l R) χ (cyclic (longWeight «ω» α))) h := by
    funext x
    simp only [P1ShortJoin.integrated, P1S4Actual.two, P1S4Short.cut, P1S4Actual.paired,
      P1S4Resolvent.operator, hm, hn]
  classical
  exact congrArg (fun K => if H : ∃ A, P1S4Actual.All A K then H.choose else 0) he

private theorem time_at {m n u v : ℝ → Plane → ℝ} {h : ℝ}
    (hm : m h = u h) (hn : n h = v h) (B J L R : Symbol) :
    timePart m n B J L R χ «ω» α l T h = timePart u v B J L R χ «ω» α l T h := by
  apply congrArg₂ (kernel h T «ω» α l)
  · funext t x y
    simp only [fieldKernel, P1S4Actual.physical, P1S4Resolvent.operator, hm]
  · funext t x y
    simp only [fieldKernel, P1S4Actual.physical, P1S4Resolvent.operator, hn]

set_option maxHeartbeats 480000 in
theorem time_path (ref : StaticConstruction.ReferenceRules) (H : Arc.Cohort S G c u A)
    (hτ : 0 < τ) (ht : τ ≤ Early.earlyTime c u)
    (P : Physics Y G' D S₀ k₀ K d) (hs : 5 ≤ S₀) (hb : TimeGap.Band χ «ω» a b T)
    (hα : Early.Split «ω» α τ T) (hl : ContDiff ℝ ∞ l)
    (hr : ∀ x, 2 ≤ ‖x‖ → l x = 0) {j : Fin M} (hγ : γ ≤ p.gap j)
    (σ : ℝ → p.At j)
    (m₀ : MediumAt G' (regularized μ G) (fun h => Arc.leftAt μ (p.chooseAt σ h) h) d)
    (n₀ : MediumAt G' (regularized μ G) (fun h => Arc.rightAt μ (p.chooseAt σ h) h) d)
    (x : Exit (fun h => Arc.leftAt μ (p.chooseAt σ h) h) χ «ω» S₀ T)
    (y : Exit (fun h => Arc.rightAt μ (p.chooseAt σ h) h) χ «ω» S₀ T)
    (hL : Pure L) (hR : Pure R) :
    ∃ c : ℝ, ∀ k : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C ≥ c,
      timeStep p «ω» α l γ L R j (p.chooseAt σ h) h C k := by
  classical
  let i := p.chooseAt σ
  let m := fun h => Arc.leftAt μ (i h) h
  let n := fun h => Arc.rightAt μ (i h) h
  have ho := Early.output p ref.calculus Early.bilinear H le_rfl hτ ht hb hα σ
    (p.z.item j).unit m₀.motion n₀.motion
  have hp (q : Fin N) :
      ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ k : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C ≥ B₀,
        LongEstimate (p.gauge j) γ h C k (p.P h)
          (lateOp m n (p.B q) (p.B q) L R χ «ω» α l h)
          (timePart m n (p.B q) (p.B q) L R χ «ω» α l T h) := by
    obtain ⟨_,hz⟩ := ho.stage q
    have hq := Early.fits p hs q
    obtain ⟨V,hV,hv⟩ := hz.bounded_support Early.bilinear P hb m₀ n₀ x y hs
      (strong_ready p j) ((p.nearby σ).mono fun _ h => h.2.1) ho.first ho.second hq hq
      hL hR (ho.diagonal q) (ho.localShort q) hl hr (hα.zero hτ) (hα.boundary ht)
    exact ⟨V,hV,hz.long_estimate hL hR hl hr hγ (strong_pad p j) hv⟩
  choose B₀ hB₀ hg using hp
  obtain ⟨b₀,_,hb₀⟩ := Arc.common_large B₀
  refine ⟨b₀,?_⟩
  intro k
  filter_upwards [eventually_all.mpr (fun q => hg q k)] with h htail C hC q
  -- Both the paired propagator and the canonical time kernel evaluate m,n at h only.
  have hm : Arc.leftAt μ (p.chooseAt σ h) h = m h := rfl
  have hn : Arc.rightAt μ (p.chooseAt σ h) h = n h := rfl
  rw [late_at (χ:=χ) («ω»:=«ω») (α:=α) (l:=l) hm hn,
    time_at (χ:=χ) («ω»:=«ω») (α:=α) (l:=l) (T:=T) hm hn]
  exact htail q C ((hb₀ q).trans hC)

theorem time_uniform (ref : StaticConstruction.ReferenceRules) (H : Arc.Cohort S G c u A)
    (hτ : 0 < τ) (ht : τ ≤ Early.earlyTime c u)
    (P : Physics Y G' D S₀ k₀ K d) (hs : 5 ≤ S₀) (hb : TimeGap.Band χ «ω» a b T)
    (hα : Early.Split «ω» α τ T) (hl : ContDiff ℝ ∞ l)
    (hr : ∀ x, 2 ≤ ‖x‖ → l x = 0) (hγ : ∀ j, γ ≤ p.gap j)
    (fl : Arc.FlightData S G G' μ d)
    (ex : ∀ {m : ℝ → Plane → ℝ}, MediumAt G' (regularized μ G) m d →
      Nonempty (Exit m χ «ω» S₀ T)) (hL : Pure L) (hR : Pure R) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ i, timeStep p «ω» α l γ L R (p.code i) i h C k := by
  refine common_cost (Q:=fun i => timeStep p «ω» α l γ L R (p.code i) i)
    (Arc.split_indices p.code (timeStep p «ω» α l γ L R) ?_)
  intro j σ
  obtain ⟨⟨m₀⟩,⟨n₀⟩⟩ := p.moving fl σ
  obtain ⟨x⟩ := ex m₀
  obtain ⟨y⟩ := ex n₀
  exact time_path p ref H hτ ht P hs hb hα hl hr (hγ j) σ m₀ n₀ x y hL hR

end Helmholtz.Nontrapping.ShellGain.Late
end
