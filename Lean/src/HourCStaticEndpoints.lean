import HourCStaticAlphabet

/-!
Choose the exterior radius before taking the subsequence. On the
actual energy support an input cutoff has uniformly bounded position
and momentum, including in the pure spatial case. Each endpoint
remainder is now an ordinary product with empty common support.
-/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal Helmholtz.P1S4TubeOps Helmholtz.P1S4Propagate
open Helmholtz.P1S4Global Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean Helmholtz.P1S4Test
open Helmholtz.P1S4Profile Helmholtz.P1S4Exterior
open scoped InnerProduct ContDiff
namespace Helmholtz.StaticConstruction

variable {m : ℝ → Plane → ℝ} {a : Plane → ℝ} {σ : ℕ → ℝ} {K : Set Pair}
    {u w : Kernel} {B D : ℝ → Op} {χ : ℝ → ℝ} {p : Program χ}
    {T ε d b R h E t s v : ℝ} {N i : ℕ} {U : Set ℝ}

theorem input_radius (hm : Smoothing m) (hw : Cutoff w D) (H : Profile χ) :
    ∃ R > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z ∈ tsupport (w h),
      level (m h) z ∈ tsupport χ → ‖z‖ ≤ R := by
  obtain ⟨c,C,hc,hC,h⟩ := hm.1
  obtain ⟨S,hs,hS⟩ := hw.1
  obtain ⟨A,hA⟩ := hs.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨L,hL⟩ := H.compact.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨1+|A|+Real.sqrt (|L| * C),by positivity,?_⟩
  filter_upwards [h,hS] with h h₁ h₂ z hz he
  have hpos := hc.trans_le (h₁.2 z.1).1
  have hx : ‖z.1‖ ≤ A := hA _ (h₂.2 z hz)
  have hy : level (m h) z ≤ |L| :=
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      ((hL _ he).trans (le_abs_self _)))
  have hsq := (div_le_iff₀ hpos).mp hy
  have hp : ‖z.2‖ ≤ Real.sqrt (|L| * C) :=
    Real.le_sqrt_of_sq_le (hsq.trans (mul_le_mul_of_nonneg_left
      (h₁.2 _).2 (abs_nonneg _)))
  rw [Prod.norm_def]
  exact max_le (by linarith [le_abs_self A,Real.sqrt_nonneg (|L| * C)])
    (by linarith [abs_nonneg A])

theorem box_compact {x : Pair} {f : Pair → ℝ}
    (hs : ∀ y : Pair, f y ≠ 0 → ‖y-x‖ ≤ d^2) : HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (d^2))
  intro y hy
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact hs y hy

theorem endpoints (law : Locality) (hm : Smoothing m) (hl : Limit m σ a)
    (hu : Cutoff u B) (hw : Cutoff w D) (H : Profile χ)
    {C : ℝ} (hBand : ∀ᶠ l in atTop, Band K (m (σ l)) U ε d C)
    (hd : d^2 < ε) {x : Pair} (hx : x ∈ K)
    {f : Pair → ℝ} (hf : ContDiff ℝ ∞ f) (hs : ∀ y : Pair, f y ≠ 0 → ‖y-x‖ ≤ d^2)
    (N : ℕ) : Along σ (fun E h =>
      (¬ P1S4Propagate.start m w χ 0 ε h x →
        ‖action h f * (filterOp m χ h * (D h)†)‖ ≤ E*h^(N:ℝ)) ∧
      (¬ (goal u ε h x ∨ spatial u B h) →
        ‖B h * action h f‖ ≤ E*h^(N:ℝ))) := by
  let F : Letter := .compact f hf (box_compact hs)
  filter_upwards [law.rapid hm hl [F,.energy χ H,.adj (.cutoff w D hw)] N,
    law.rapid hm hl [.cutoff u B hu,F] N] with E h₁ h₂
  filter_upwards [h₁,h₂,hBand] with l g k hb
  let h := σ l
  have hf' : Product m h [F] (action h f) (Function.support f) :=
    .single (show Acts m h F _ _ from ⟨rfl,rfl⟩)
  constructor
  · intro hn
    have hχ : Product m h [.energy χ H] (filterOp m χ h)
        {z | level (m h) z ∈ tsupport χ} := .single ⟨rfl,rfl⟩
    have hw' : Product m h [.adj (.cutoff w D hw)] ((D h)†) (tsupport (w h)) :=
      .single ⟨D h,⟨rfl,rfl⟩,rfl⟩
    apply g _ _ (hf'.split (hχ.split hw'))
    rintro z ⟨hz,hz',hz''⟩
    have hd' := hs z hz
    exact hn ⟨norm_nonneg _,⟨z,hz'',by rw [dist_comm,dist_eq_norm];exact hd'.trans_lt hd⟩,
      ⟨_,hz',hb.nearby x hx z hd'⟩⟩
  intro hn
  have hu' : Product m h [.cutoff u B hu] (B h) (tsupport (u h)) := .single ⟨rfl,rfl⟩
  apply k _ _ (hu'.split hf')
  rintro z ⟨hz,hz'⟩
  exact hn (Or.inl ⟨z,hz,by rw [dist_comm,dist_eq_norm];exact (hs _ hz').trans_lt hd⟩)

theorem spectral_window (law : Locality) (hm : Smoothing m) (hl : Limit m σ a)
    (p : Program χ) {f : Pair → ℝ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hsep : ∀ z ∈ tsupport f, level a z ∉ tsupport p.η) (N : ℕ) :
    Along σ (fun E h => ‖action h f * filterOp m p.η h‖ ≤ E*h^(N:ℝ)) := by
  let F := Letter.compact f hf hk
  obtain ⟨δ,hδ,hn⟩ := WFA1.variable_gap hl hk.isCompact p.larger.compact.isCompact hsep
  filter_upwards [law.rapid hm hl [F,.energy p.η p.larger] N] with E h
  filter_upwards [h,hn] with l hg hgap
  let h := σ l
  have hf' : Product m h [F] (action h f) (Function.support f) := .single ⟨rfl,rfl⟩
  have he : Product m h [.energy p.η p.larger] (filterOp m p.η h)
      {z | level (m h) z ∈ tsupport p.η} := .single ⟨rfl,rfl⟩
  apply hg _ _ (hf'.split he)
  rintro z ⟨hz,h₁⟩
  have h₂ := hδ.trans_le (hgap z (subset_tsupport _ hz) _ h₁)
  by_cases hh : m h z.1 = 0
  · have hz' : 0 < level (m h) z := p.larger.positive h₁
    simp [level,hh] at hz'
  have hzero : WFA1.defect (m h) z (level (m h) z) = 0 := by
    rw [WFA1.defect,level,mul_div_cancel₀ _ hh,sub_self]
  exact (abs_pos.mp h₂) hzero

theorem outer_initial (law : Locality) (hm : Smoothing m) (hl : Limit m σ a)
    (hw : Cutoff w D) (H : Profile χ)
    (hr : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z ∈ tsupport (w h), level (m h) z ∈ tsupport χ → ‖z‖ ≤ R)
    (A : Family) (θ : Param) (hθ : A.Region θ 0) (N : ℕ) :
    Along σ (fun E h => (∀ z : Pair, ‖z‖ ≤ R → A.test θ 0 z = 0) →
      ‖A.quant h θ 0 * (filterOp m χ h * (D h)†)‖ ≤ E*small h N) := by
  filter_upwards [law.tiny hm hl [.family A,.energy χ H,.adj (.cutoff w D hw)] N] with E h
  filter_upwards [h,hl.1.eventually hr] with l hg hh he
  let h := σ l
  have hf : Product m h [.family A] (A.quant h θ 0) (Function.support (A.test θ 0)) :=
    .single ⟨θ,0,hθ,rfl,rfl⟩
  have hχ : Product m h [.energy χ H] (filterOp m χ h)
      {z | level (m h) z ∈ tsupport χ} := .single ⟨rfl,rfl⟩
  have hw' : Product m h [.adj (.cutoff w D hw)] ((D h)†) (tsupport (w h)) :=
    .single ⟨D h,⟨rfl,rfl⟩,rfl⟩
  apply hg _ _ (hf.split (hχ.split hw'))
  rintro z ⟨hz,hz',hz''⟩
  exact hz (he z (hh z hz'' hz'))

#print axioms endpoints
#print axioms spectral_window
#print axioms outer_initial
end Helmholtz.StaticConstruction
end
