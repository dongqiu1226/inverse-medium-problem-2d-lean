import HourFTerminalGap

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


open Helmholtz.P1S4Exterior (window window_limited SymbolRules guarded clock_speed focus
  source_bound exterior_bound observable_bound)
open Helmholtz.P1S4Moving (Program speed stage speed_total clock_shift)
open Helmholtz.P1S4TubeOps (loss loss_pos order)
open Helmholtz.P1S4Test (action)
open Helmholtz.P1S4Selection (upgrade selection)
open Helmholtz.P1S4Resolvent (resolves resolvent)
open Helmholtz.P1S4Calculus (propagator)
open Helmholtz.P1S4Local (final_cutoff)

variable {m : ℝ → Plane → ℝ} {Ψ : ℝ → ℝ → Pair → Pair} {χ : ℝ → ℝ}
    {S T R b h t E : ℝ} {X D J : Op}

/-- The renormalized clock traversed for |t| acts by the *original*
physical spectral multiplier after insertion of χ. -/
theorem clock_end (p : Program χ) (hj : IsSelfAdjoint J) (D : Op) (h t : ℝ) :
    stage (p.Q J) (speed h t) |t| * (propagator J χ h 0 * D) =
      propagator J χ h t * D := by
  rw [stage,speed_total,Program.Q,clock_shift p.clock hj h t,mul_assoc]

/- CFC propagation outside one compact phase-space window, with
a window independent of the time and the exponent. The static
commutators in SymbolRules are the same ones used for Calculus. -/
set_option maxHeartbeats 1000000 in
theorem global_window (hc : SymbolRules) (hm : Smoothing m) (hu : LimitUniqueness m)
    (hf : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (H : Profile χ) (hs : 0 < S) (hT : 0 ≤ T) :
    ∃ θ : Pair → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    ∀ N : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      ∀ f : Signal, (∀ᵐ y : Plane, y ∉ ball S → f y = 0) →
      ‖(1-action h θ) (Helmholtz.P1S4Resolvent.operator m χ h t f)‖ ≤ D*h^N*‖f‖ := by
  obtain ⟨p,hp⟩ := guarded H
  obtain ⟨U,hU,hη,hu₀,hv⟩ := hp.agrees
  obtain ⟨b,hb,hb'⟩ := clock_speed hm p
  have hw := final_cutoff hs
  obtain ⟨R,hR,h₁⟩ := hc m _ _ _ _ χ T 1 hm hw hw H hT zero_lt_one
    p U hU hη hu₀ hv b hb hb'
  obtain ⟨_,hwin⟩ := window_limited hR hb.le hT
  obtain ⟨F,_,hF⟩ := Helmholtz.P1S4Exterior.source_bound hw H
  obtain ⟨G,_,hG⟩ := exterior_bound hR hb.le hT
  refine ⟨Helmholtz.P1S4Exterior.window R b T,hwin.smooth,hwin.pure.compact,?_⟩
  intro N
  let A := fun h t => ((1:Op) - action h (Helmholtz.P1S4Exterior.window R b T)) *
    (Helmholtz.P1S4Resolvent.operator m χ h t * (truncate 0 S)†)
  let P := fun h D => ∀ t, |t| ≤ T → ‖A h t‖ ≤ D*h^N
  suffices hh : ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), P h D by
    obtain ⟨D,hD,hd⟩ := hh
    refine ⟨D,hD,?_⟩
    filter_upwards [hd] with h hh t ht f hsup
    have hv' := ((A h t).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (hh t ht) (norm_nonneg f))
    change ‖(1-action h (Helmholtz.P1S4Exterior.window R b T))
      (Helmholtz.P1S4Resolvent.operator m χ h t (ContinuousLinearMap.adjoint (truncate 0 S) f))‖ ≤ _ at hv'
    rwa [input_identity hs hsup] at hv'
  apply upgrade P
  · intro h hh L L' hl hL t ht
    exact (hL t ht).trans (mul_le_mul_of_nonneg_right hl (pow_nonneg hh.le N))
  intro τ hτ
  obtain ⟨ψ,a,Φ,hψ,hl,_⟩ := selection m hm hu Ψ hf τ hτ
  let σ := τ ∘ ψ
  obtain ⟨α,hα,hk,ha,hsep⟩ := focus hl.2.1.continuous hl.2.2.1 hU hη hR hb.le hT
  obtain ⟨d,hd⟩ := (h₁ σ a hl α hα hk ha hsep).exists
  have h₂ := hd 0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    0 ⟨le_rfl,zero_le_one⟩ N
  obtain ⟨C,_,hC⟩ := observable_bound hR b T (order N) 0
  obtain ⟨E,he,hf',hg,hc',he'⟩ := (h₂.and ((eventually_ge_atTop F).and
    ((eventually_ge_atTop G).and ((eventually_ge_atTop C).and (eventually_ge_atTop (1:ℝ)))))).exists
  refine ⟨ψ,loss (E^4) T N,hψ,loss_pos (by positivity) _ _,?_⟩
  have hsmall : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ h ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with h hh h1
    exact ⟨hh,(show h < 1 from h1).le⟩
  filter_upwards [he,hl.1.eventually hF,hl.1.eventually hb',hl.1.eventually hsmall,
    hl.1.eventually (resolves hm)] with l h₃ h₄ h₅ hh hj t ht
  let h := σ l
  let J := Helmholtz.P1S4Resolvent.resolvent (m h) h
  have hw' := (h₃ t ht).spatial.walls hR hb.le hh.1 (zero_le_one.trans he') h₅
    (fun s hs' => (hC s hs' _ hh.1).trans hc') (τ:=|t|) ⟨abs_nonneg _,ht⟩
  have hx := Helmholtz.P1S4Moving.exterior (p.clock.self hj.2) ((hG _ hh.1).trans hg)
    ((h₄ J).trans hf') he' hh.1 hh.2 ⟨abs_nonneg t,ht⟩ hw'
  erw [clock_end p hj.2 _ h t,Real.rpow_natCast] at hx
  exact hx

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal
end
