import FinishDGram
import NextA2Window
import NextA3Diagonal

/-! Uniformity in Lemma 4.6. A counterexample to a common estimate
would define a pair of admissible coefficients at each scale. Selecting
these first avoids choosing an implicit constant separately for each
member of the family. No continuity in h of the selection is used. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Filter Set MeasureTheory
open scoped Topology ContDiff Real
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Actual (near)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Concentration.Virial (C1Close compactC1 flatOutside)
open Helmholtz.Paper.SmoothFamily (full_near)
open Helmholtz.Paper.SmoothRows (smoothAt rho)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Late (GramAt AngularBox)
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 2048

variable {S : Set Medium} {G U : Set Coeff} {l u L S₀ K k₀ d : ℝ}
    {μ : Measure Plane} [IsProbabilityMeasure μ]
    {Y : Radial.Profile} {D : Operators} {Z : Set Phase} {ρ r R η s : ℝ}
    {χ : ℝ → ℝ}

private theorem gram_at {m n v w : ℝ → Plane → ℝ} {h a b T C : ℝ}
    {B J E F : Symbol} {«ω» α : ℝ → ℝ} (hm : m h = v h) (hn : n h = w h)
    (H : GramAt m n D S₀ a b T B J E F χ «ω» α h C) :
    GramAt v w D S₀ a b T B J E F χ «ω» α h C := by
  classical
  let A := shortWeight «ω» α
  have he : P1ShortJoin.integrated (P1S4Actual.two m n B J E F χ (cyclic A)) h =
      P1ShortJoin.integrated (P1S4Actual.two v w B J E F χ (cyclic A)) h := by
    funext x
    simp only [P1ShortJoin.integrated, P1S4Actual.two, P1S4Short.cut, P1S4Actual.paired,
      P1S4Resolvent.operator, hm, hn]
  have ho : Late.partOp m n B J E F χ A h = Late.partOp v w B J E F χ A h :=
    congrArg (fun K => if H : ∃ P, P1S4Actual.All P K then H.choose else 0) he
  have hk : Late.partK m n B J E F χ A T h = Late.partK v w B J E F χ A T h := by
    apply congrArg₂ (piece h T A)
    · funext t x y
      simp only [fieldKernel, P1S4Actual.physical, P1S4Resolvent.operator, hm]
    · funext t x y
      simp only [fieldKernel, P1S4Actual.physical, P1S4Resolvent.operator, hn]
  unfold GramAt at H ⊢
  dsimp only [A] at ho hk
  rw [hm, hn, ho, hk] at H
  exact H

theorem Cohort.full_compact (H : Cohort S G l u L) : compactC1 G := by
  intro v hv
  obtain ⟨φ,hφ,w,hw,ht⟩ := H.compact v hv
  refine ⟨w,hw,φ,hφ,?_⟩
  intro ε hε
  filter_upwards [ht ε hε] with j hj x
  have hx := full_near hε (H.exterior _ (hv (φ j))) (H.exterior _ hw) hj x
  rw [Real.dist_eq,dist_eq_norm] at hx
  exact hx

theorem Cohort.moving_range (H : Cohort S G l u L) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    (σ : ℝ → S) : Early.Range (movingAt μ σ) (l/2) (2*u) (2*u) := by
  obtain ⟨h₀,h₀',hu⟩ := H.uniform hμ (half_pos H.lower)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h₀')]
    with h hh hs x
  have hp : 0 < h := hh
  have hm := H.incl (σ h).property
  have hf : FirstBound (smoothAt μ (σ h).val.n h) (2*u) :=
    signed_first hμ (H.first _ hm) (Real.rpow_nonneg hp.le rho)
  exact ⟨H.range hm hf (hu h hp (show h < h₀ from hs).le _ hm) le_rfl x,hf.grad x⟩

theorem Cohort.moving_close (H : Cohort S G l u L) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    (σ : ℝ → S) (hs : 0 < s) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ w ∈ G, C1Close (movingAt μ σ h) w (2*s) := by
  obtain ⟨h₀,h₀',hu⟩ := H.uniform hμ (show 0 < 2*s by positivity)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h₀')]
    with h hh ht
  have hm := H.incl (σ h).property
  exact ⟨_,hm,hu h hh (show h < h₀ from ht).le _ hm⟩

theorem Experiment.lemma_4_6 (P : Experiment S G U μ Y D l u L S₀ K k₀ d)
    (H : Profile χ) (hρ : 1 < ρ) (hz : IsCompact Z)
    (hx : ∀ z ∈ Z, ‖z.1‖ ≤ ρ) (he : ∀ z ∈ Z, z.2 ≠ 0)
    (hr : 0 < r) (hR : 0 < R) (hη : 0 < η) :
    ∃ (a b T τ s : ℝ) («ω» : ℝ → ℝ), 0 < a ∧ a < b ∧ TimeGap.Energy χ a b ∧
      TimeGap.Clock «ω» T ∧ 0 < τ ∧ 0 < s ∧
      ∀ p ∈ Z, ∀ q ∈ Z, ∀ B J E F : Symbol, Causal.Fits S₀ B → Causal.Fits S₀ J →
      Causal.Fits S₀ E → Causal.Fits S₀ F → near B p s → near E q s →
      AngularBox χ r R η B J → AngularBox χ r R η E F →
      ∀ α : ℝ → ℝ, ContDiff ℝ 1 α → α 0 = 1 → (∀ t, α t ≠ 0 → |t| ≤ 2*π*τ) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v ∈ S, ∀ w ∈ S,
        GramAt (smoothAt μ v.n) (smoothAt μ w.n) D S₀ a b T B J E F χ «ω» α h C := by
  obtain ⟨_,a,b,ha,hb,energy,_,_⟩ := Early.energy_band H
  obtain ⟨T,«ω»,hω,ready,_⟩ := TimeGap.shared_clock P.reference P.physics.spectral P.finite
    P.escape P.physics.radius energy energy
  have hu : 0 < 2*u := mul_pos (by norm_num) (P.co.lower.trans_le P.co.upper)
  have flat (w) (hw : w ∈ G) : flatOutside w ρ :=
    fun x h => P.co.exterior w hw x (hρ.trans h)
  obtain ⟨τ,s,ht,hs,hg⟩ := Late.lemma_4_6 P.reference.calculus P.physics (energy.band hω)
    P.co.full_compact (fun w h => (P.geo w h).1) (fun w h => (P.co.first w h).cd)
    (fun _ h => P.co.bounds h) hρ flat (fun w h => (P.geo w h).2)
    hz hx he (half_pos P.co.lower) hu hu hr hR hη
  refine ⟨a,b,T,τ,s,«ω»,ha,hb,energy,hω,ht,hs,?_⟩
  intro p hp q hq B J E F hb₁ hj he₁ hf nb ne bo bi α hα hα₀ hα'
  let Q (i : ↥S × ↥S) (h C : ℝ) (_ : ℕ) :=
    GramAt (smoothAt μ i.1.val.n) (smoothAt μ i.2.val.n) D S₀ a b T B J E F χ «ω» α h C
  have path (σ : ℝ → ↥S × ↥S) : ∃ c : ℝ, ∀ k : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ C ≥ c, Q (σ h) h C k := by
    let σ₁ := fun h => (σ h).1
    let σ₂ := fun h => (σ h).2
    obtain ⟨M⟩ := P.flight.motion σ₁
    obtain ⟨N⟩ := P.flight.motion σ₂
    obtain ⟨X⟩ := ready M.motion d (M.family.and (M.admitted.mono (fun _ v => v.1)))
    obtain ⟨V⟩ := ready N.motion d (N.family.and (N.admitted.mono (fun _ v => v.1)))
    obtain ⟨c,_,hc⟩ := hg (movingAt μ σ₁) (movingAt μ σ₂) _ M N X V
      (P.co.moving_range P.flight.unit σ₁) (P.co.moving_range P.flight.unit σ₂)
      (P.co.moving_close P.flight.unit σ₁ hs) p hp q hq B J E F hb₁ hj he₁ hf nb ne bo bi
      α hα hα₀ hα'
    refine ⟨c,fun k => ?_⟩
    filter_upwards [hc,self_mem_nhdsWithin] with h hc' hh C hC
    have hmono := Late.GramAt.mono (show 0 < h from hh) hC hc'
    exact gram_at (m:=movingAt μ σ₁) (n:=movingAt μ σ₂) (h:=h)
      (v:=smoothAt μ (σ h).1.val.n) (w:=smoothAt μ (σ h).2.val.n)
      (H:=hmono) rfl rfl
  obtain ⟨C,hC,huniform⟩ := Late.common_cost (Q:=Q) path
  refine ⟨C,hC,?_⟩
  filter_upwards [huniform 0] with h hh v hv w hw
  exact hh (⟨v,hv⟩,⟨w,hw⟩)

#print axioms Cohort.full_compact
#print axioms Experiment.lemma_4_6
end Helmholtz.Nontrapping.ShellGain.Arc
end
