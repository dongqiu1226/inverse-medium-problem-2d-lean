import WFA3Angular

/-! Lemmas 4.4 and 4.8. For fixed smoothed media, a single
positive time and phase radius works on the entire chosen compact
region before the final output cutoffs are selected. -/
noncomputable section
open Set Metric Filter Topology
open Helmholtz.Data Helmholtz.P1Path Helmholtz.ShortSymbol Helmholtz.Interfaces
open Helmholtz.P1S4Actual Helmholtz.P1S4Regular Helmholtz.P1S4Moving
open Helmholtz.P1S4Profile
namespace Helmholtz.WFA3

def LocalShort (m n : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (b d : Symbol) (τ : ℝ) :=
  ∀ e f : Symbol, Pure e → Pure f →
    ∀ L : Plane → ℂ, Continuous L → HasCompactSupport L →
    ∀ ω : ℝ → ℂ, ContDiff ℝ 1 ω → HasCompactSupport ω → ω 0 = 1 →
    (∀ s, ω s ≠ 0 → |s| ≤ τ) →
    ShortGoal m n b d χ (integralOp (two m n b d e f χ ω))
      (integralOp (restricted m n b d χ L ω)) (quantization (fun y => L y^2))

variable {χ : ℝ → ℝ} {m n : ℝ → Plane → ℝ}

theorem LocalShort.mono {b d : Symbol} {τ t : ℝ}
    (h : LocalShort m n χ b d τ) (ht : t ≤ τ) :
    LocalShort m n χ b d t :=
  fun e f he hf L hl hk ω hω hc h₀ hw =>
    h e f he hf L hl hk ω hω hc h₀ (fun s hs => (hw s hs).trans ht)

theorem circumscribe {z : Phase} {b : Symbol} (hb : Pure b) (hv : b z.1 z.2 = 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball z r, ∀ d : Symbol, near d y r → Inside d b := by
  have h : ∀ᶠ p in 𝓝 z, Function.uncurry b p ≠ 0 :=
    hb.smooth.continuous.continuousAt.eventually_ne (ne_of_eq_of_ne hv one_ne_zero)
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro y hy d hd x ξ hx
  apply hs (a := (x,ξ))
  have h₁ := hd (x,ξ) (subset_tsupport _ hx)
  rw [mem_ball] at hy ⊢
  exact (dist_triangle _ y _).trans_lt (by linarith)

theorem common_window (hc : Calculus) (hm : Smoothing m) (hn : Smoothing n)
    (hu : LimitUniqueness m) (hv : LimitUniqueness n)
    {Ψ Φ : ℝ → Flow}
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (hΦ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (n h) z (fun t => Φ h t z))
    (H : Profile χ) {Z : Set Phase} (hZ : IsCompact Z) (hz : ∀ z ∈ Z, z.2 ≠ 0) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ z ∈ Z, ∀ b d : Symbol, Pure b → Pure d →
      near b z τ → near d z τ → LocalShort m n χ b d τ := by
  classical
  have h (z : Z) : ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball z.val r,
      ∀ b d : Symbol, Pure b → Pure d → near b y r → near d y r →
        LocalShort m n χ b d r := by
    obtain ⟨B,l,R,hB,h₀⟩ := angular_patch (hz _ z.property) H
    obtain ⟨r,hr,hs⟩ := circumscribe (z := z.val) ⟨hB.bSmooth,hB.bCompact⟩ h₀
    obtain ⟨t,ht,hg⟩ := short_before_shrinking hc hm hn hu hv hΨ hΦ hB H.positive
    refine ⟨min r t,lt_min hr ht,?_⟩
    intro y hy b d hb hd hb' hd'
    have hi := hs y (ball_subset_ball (min_le_left _ _) hy)
    exact LocalShort.mono (hg b d hb hd
      (hi b (fun p hp => (hb' p hp).trans (min_le_left _ _)))
      (hi d (fun p hp => (hd' p hp).trans (min_le_left _ _)))) (min_le_right _ _)
  choose r hr hshort using h
  let U := fun z : Z => ball z.val (r z)
  have cover : Z ⊆ ⋃ z, U z := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩
  obtain ⟨s,hs⟩ := hZ.elim_finite_subcover U (fun _ => isOpen_ball) cover
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i : ↥s, t < r i.val :=
    eventually_all.mpr fun i =>
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hr i.val))
  obtain ⟨τ,hτ,hmin⟩ := (Filter.Eventually.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin) ht).exists
  refine ⟨τ,hτ,?_⟩
  intro z hz' b d hb hd hb' hd'
  obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp (hs hz')
  have hle := (hmin ⟨i,hi⟩).le
  exact (hshort i z hy b d hb hd (fun p hp => (hb' p hp).trans hle)
    (fun p hp => (hd' p hp).trans hle)).mono hle

#print axioms LocalShort.mono
#print axioms circumscribe
#print axioms common_window
end Helmholtz.WFA3
end
