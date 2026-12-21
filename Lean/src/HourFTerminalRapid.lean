import HourFTerminalCosine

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


open Helmholtz.P1S4Exterior (SymbolRules)
open Helmholtz.P1S4Test (action cutoff_uniform)
open Helmholtz.P1S4Calculus (norm_bound)

variable {m : ℝ → Plane → ℝ} {Ψ : ℝ → ℝ → Pair → Pair} {χ : ℝ → ℝ}
    {ψ : Symbol} {W : Op} {S T₀ T R h : ℝ} {K : Set Pair}

theorem fixed_support (hp : Pure ψ) :
    ∃ R : ℝ, 0 < R ∧ ∀ h > 0, ∀ f : Signal, ∀ᵐ y : Plane, R < ‖y‖ → fixedOp ψ h f y = 0 := by
  obtain ⟨R,hR,hq⟩ := hp.compact.isCompact.isBounded.exists_pos_norm_le
  refine ⟨R,hR,fun h hh f => ?_⟩
  filter_upwards [(hp.realizes hh).acts f] with y hy hry
  have he (ξ : Plane) : ψ y ξ = 0 := by
    by_contra hn
    have hb : (y,ξ) ∈ tsupport (Function.uncurry ψ) := subset_tsupport _ hn
    exact hry.not_ge ((_root_.norm_fst_le (y,ξ)).trans (hq _ hb))
  rw [hy,hp.pairs hh]
  simp [Helmholtz.P1S4Rows.series,Helmholtz.P1S4Rows.value,lift,he]

theorem coarse_error (law : CosineLaw) (hm : Smoothing m) (H : Profile χ)
    (hs : 0 < S) (hT : 0 ≤ T) (hw : spatial (decayWeight 1) W) (hp : Pure ψ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      ∀ f : Signal, (∀ᵐ y : Plane, y ∉ ball S → f y = 0) → ∀ k : Signal,
      ‖inner ℂ ((ContinuousLinearMap.id ℂ Signal - fixedOp ψ h)
        (Helmholtz.P1S4Resolvent.operator m χ h t f)) k‖ ≤ D/h^4*‖f‖*‖W (W k)‖ := by
  obtain ⟨D,hD,hd⟩ := second_moment law hm H hs hT hw
  obtain ⟨R,hR,hr⟩ := fixed_support hp
  obtain ⟨C,hC,hc⟩ := cutoff_uniform hp.cutoff
  obtain ⟨A,hA,ha⟩ := norm_bound H.smooth.continuous H.compact
  let B := (1+R^2)*C*A
  have hB : 0 < B := by unfold B; positivity
  refine ⟨D+B,by positivity,?_⟩
  filter_upwards [hd,hc,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with h hh hc' h₀ h₁ t ht f hsup k
  have hpos : 0 < h := h₀
  let u := Helmholtz.P1S4Resolvent.operator m χ h t f
  have hu : ‖u‖ ≤ A*‖f‖ := ((Helmholtz.P1S4Resolvent.operator m χ h t).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (ha _ _ _) (norm_nonneg _))
  have hv : ‖fixedOp ψ h u‖ ≤ C*(A*‖f‖) :=
    ((fixedOp ψ h).le_opNorm u).trans (mul_le_mul hc' hu (norm_nonneg _) hC.le)
  have hm' := compact_dual hw (hr h hpos u) k
  have hg : ‖inner ℂ (fixedOp ψ h u) k‖ ≤ B/h^4*‖f‖*‖W (W k)‖ := by
    refine hm'.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    calc
      _ ≤ (1+R^2)*(C*(A*‖f‖)) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = B*‖f‖ := by unfold B; ring
      _ ≤ B/h^4*‖f‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (le_div_iff₀ (by positivity)).mpr (mul_le_of_le_one_right hB.le
          (pow_le_one₀ hpos.le (show h ≤ 1 from (show h < 1 from h₁).le)))
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,inner_sub_left]
  exact (norm_sub_le _ _).trans ((add_le_add (hh t ht f hsup k) hg).trans_eq
    (by rw [add_div,add_mul,add_mul]))

/-- The physical operator in the outgoing decomposition, with the
same cutoff for all weights h^N and all terminal times. -/
theorem rapid (hc : SymbolRules) (law : CosineLaw) (hm : Smoothing m)
    (hu : LimitUniqueness m)
    (hf : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (H : Profile χ) (hs : 0 < S) (h₀ : 0 ≤ T₀) (hT : 0 ≤ T) (hk : IsCompact K)
    (harr : Arrival m Ψ χ S T₀ T K) (hp : Pure ψ)
    (hone : ∀ z ∈ K, ∀ᶠ q in 𝓝 z, ψ q.1 q.2 = 1) (hw : spatial (decayWeight 1) W) :
    ∃ b : Symbol, Pure b ∧ tsupport (lift b) ⊆ tsupport (lift ψ) ∧
      ∀ N : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc T₀ T,
        ∀ f : Signal, (∀ᵐ y : Plane, y ∉ ball S → f y = 0) →
        ∃ v : Signal, ‖v‖ ≤ D*h^N*‖f‖ ∧ (ContinuousLinearMap.id ℂ Signal - fixedOp b h)
          (Helmholtz.P1S4Resolvent.operator m χ h t f) = W v := by
  obtain ⟨θ,ht,hkθ,hθ⟩ := global_window hc hm hu hf H hs hT
  have hb := pure_outgoing ht hkθ hp
  obtain ⟨A,hA,ha⟩ := coarse_error law hm H hs hT hw hb
  refine ⟨_,hb,support_outgoing θ ψ,?_⟩
  intro N
  obtain ⟨C,hC,hc'⟩ := hθ (2*N+4)
  obtain ⟨D,hD,hd⟩ := hole_rapid hc.calculus hm hu hf H hs h₀ hT hk harr hp hone
    ht hkθ (2*N+4)
  refine ⟨1+A+(C+D),by positivity,?_⟩
  filter_upwards [ha,hc',hd,self_mem_nhdsWithin] with h h₁ h₂ h₃ hh t ht' f hsup
  have ht'' : |t| ≤ T := by rw [abs_of_nonneg (h₀.trans ht'.1)]; exact ht'.2
  refine weighted_rapid hw hh hA.le (add_nonneg hC.le hD.le) N f ?_ (h₁ t ht'' f hsup)
  let u := Helmholtz.P1S4Resolvent.operator m χ h t f
  have he : (ContinuousLinearMap.id ℂ Signal - fixedOp (outgoing θ ψ) h) u =
      (1-action h θ) u + (action h θ-fixedOp (outgoing θ ψ) h) u := by
    change u - fixedOp (outgoing θ ψ) h u =
      (u-action h θ u) + (action h θ u - fixedOp (outgoing θ ψ) h u)
    abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add (h₂ t ht'' f hsup) (h₃ t ht' f hsup)).trans_eq
    (by rw [add_mul,add_mul]))

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal
end
