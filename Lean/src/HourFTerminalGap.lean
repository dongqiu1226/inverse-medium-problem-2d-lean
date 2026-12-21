import HourFTerminalSymbols

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.P1S4Actual (Pure fixedOp lift)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Local (cutoff truncate cutoff_one cutoff_zero cutoff_mult)
open Helmholtz.Interfaces (Pair Smoothing LimitUniqueness Trajectory)
open Helmholtz.ShortSymbol (Symbol)


open Helmholtz.P1S4Test (action)
open Helmholtz.P1S4Local (final final_near final_cutoff)
open Helmholtz.Interfaces (separatedAt)
open Helmholtz.P1S4Moving (Calculus)

/-- Endpoints of the enlarged initial disk and enlarged energy band. -/
def Arrival (m : ℝ → Plane → ℝ) (Ψ : ℝ → ℝ → Pair → Pair) (χ : ℝ → ℝ)
    (S T₀ T : ℝ) (K : Set Pair) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc T₀ T, ∀ z : Pair,
    ‖z.1‖ ≤ 3*S → (∃ E ∈ tsupport χ, |‖z.2‖^2 / m h z.1 - E| < ε) → Ψ h t z ∈ K

def outgoing (θ : Pair → ℝ) (ψ : Symbol) : Symbol :=
  Function.curry (θ * Function.uncurry ψ)

def hole (θ : Pair → ℝ) (ψ : Symbol) : Symbol :=
  Function.curry (θ - θ * Function.uncurry ψ)

variable {K : Set Pair} {θ : Pair → ℝ} {ψ : Symbol} {m : ℝ → Plane → ℝ}
    {Ψ : ℝ → ℝ → Pair → Pair} {χ : ℝ → ℝ} {S T₀ T h : ℝ}

theorem pure_outgoing (ht : ContDiff ℝ ∞ θ) (hk : HasCompactSupport θ) (hp : Pure ψ) :
    Pure (outgoing θ ψ) := ⟨ht.mul hp.smooth,hk.mul_right⟩

theorem pure_hole (ht : ContDiff ℝ ∞ θ) (hk : HasCompactSupport θ) (hp : Pure ψ) :
    Pure (hole θ ψ) := ⟨ht.sub (ht.mul hp.smooth),hk.sub hk.mul_right⟩

theorem support_outgoing (θ : Pair → ℝ) (ψ : Symbol) :
    tsupport (lift (outgoing θ ψ)) ⊆ tsupport (lift ψ) := by
  apply closure_mono
  intro z hz
  change (↑(θ z * ψ z.1 z.2) : ℂ) ≠ 0 at hz
  rw [Complex.ofReal_mul] at hz
  exact right_ne_zero_of_mul hz

theorem hole_action (ht : ContDiff ℝ ∞ θ) (hk : HasCompactSupport θ) (hp : Pure ψ)
    (hh : 0 < h) :
    fixedOp (hole θ ψ) h = action h θ - fixedOp (outgoing θ ψ) h :=
  Helmholtz.P1S4Exterior.compact_action_sub ht hk (ht.mul hp.smooth) hk.mul_right hh

theorem hole_gap (hs : 0 < S) (hk : IsCompact K)
    (harr : Arrival m Ψ χ S T₀ T K) (θ : Pair → ℝ)
    (hone : ∀ z ∈ K, ∀ᶠ q in 𝓝 z, ψ q.1 q.2 = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc T₀ T,
      separatedAt m Ψ (fun _ => lift (hole θ ψ)) (fun _ => final S) χ δ h t := by
  let U := (tsupport (lift (hole θ ψ)))ᶜ
  have hsub : K ⊆ U := by
    intro z hz
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [hone z hz] with q hq
    change (↑(θ q - θ q * ψ q.1 q.2) : ℂ) = 0
    simp [hq]
  obtain ⟨r,hr,hr'⟩ := hk.exists_cthickening_subset_open
    (isClosed_tsupport _).isOpen_compl hsub
  obtain ⟨ε,hε,ha⟩ := harr
  let δ := min (min S ε) (r/2)
  have hd : 0 < δ := lt_min (lt_min hs hε) (half_pos hr)
  have hs' : δ ≤ S := (min_le_left _ _).trans (min_le_left _ _)
  have he : δ ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have hr'' : δ ≤ r/2 := min_le_right _ _
  refine ⟨δ,hd,?_⟩
  filter_upwards [ha] with h h₁ t ht z w hz hw hen
  obtain ⟨x,hx,hxz⟩ := hz
  obtain ⟨y,hy,hyw⟩ := hw
  obtain ⟨E,hE,hEz⟩ := hen
  have hz' := h₁ t ht z (final_near hs ⟨x,hx,hxz.trans_le hs'⟩) ⟨E,hE,hEz.trans_le he⟩
  by_contra! hn
  apply hr' (Metric.mem_cthickening_of_dist_le y (Ψ h t z) r _ hz' ?_) hy
  rw [dist_comm]
  exact (dist_triangle _ w _).trans (by linarith)

theorem hole_rapid (hc : Calculus) (hm : Smoothing m) (hu : LimitUniqueness m)
    (hf : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (H : Profile χ) (hs : 0 < S) (h₀ : 0 ≤ T₀) (hT : 0 ≤ T) (hk : IsCompact K)
    (harr : Arrival m Ψ χ S T₀ T K) (hp : Pure ψ)
    (hone : ∀ z ∈ K, ∀ᶠ q in 𝓝 z, ψ q.1 q.2 = 1)
    (ht : ContDiff ℝ ∞ θ) (hkθ : HasCompactSupport θ) (N : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc T₀ T, ∀ f : Signal,
      (∀ᵐ y : Plane, y ∉ ball S → f y = 0) →
      ‖(action h θ - fixedOp (outgoing θ ψ) h) (Helmholtz.P1S4Resolvent.operator m χ h t f)‖ ≤ D*h^N*‖f‖ := by
  obtain ⟨δ,hδ,hd⟩ := hole_gap hs hk harr θ hone
  have hx := hc m _ _ _ _ χ T δ hm (pure_hole ht hkθ hp).cutoff (final_cutoff hs) H hT hδ
  obtain ⟨D,hD,hd'⟩ := Helmholtz.P1S4Global.rapid _ hm hu Ψ hf _ _ _ _ hT hδ
    (hx.charts hm Ψ) N
  refine ⟨D,hD,?_⟩
  filter_upwards [hd,hd',self_mem_nhdsWithin] with h h₁ h₂ hh t htime f hf'
  have hb := h₂ t (by rw [abs_of_nonneg (h₀.trans htime.1)]; exact htime.2) (h₁ t htime)
  have hv := ((Helmholtz.P1S4Mean.localized (fixedOp (hole θ ψ)) (fun _ => truncate 0 S)
    (Helmholtz.P1S4Resolvent.operator m χ) h t).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg f))
  change ‖fixedOp (hole θ ψ) h (Helmholtz.P1S4Resolvent.operator m χ h t (ContinuousLinearMap.adjoint (truncate 0 S) f))‖ ≤ _ at hv
  rwa [input_identity hs hf',hole_action ht hkθ hp hh] at hv

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal
end
