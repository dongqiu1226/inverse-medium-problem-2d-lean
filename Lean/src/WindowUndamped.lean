import WindowWeightedStone

/-!
Lemma 4.3. Passage to ε=0 inside a finite time piece, followed by
the weighted energy integral. No resolvent limit at fixed energy
appears in these two applications of dominated convergence.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone

open Set MeasureTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {E : Ω → ℝ} {σ h ε T a b : ℝ} {U : ℝ → Op}

theorem full_continuity (onto : Function.Surjective Φ) (hE : Measurable E)
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t)) (f : Signal) :
    Continuous (fun t => U t f) := by
  choose P Q hp cut hq clip using fun j : ℕ => spectral_cutoffs onto hE j (by positivity)
  have hv := cut_strong hE cut f
  have hun : TendstoUniformly (fun j t => U t (P j f)) (fun t => U t f) atTop := by
    refine Metric.tendstoUniformly_iff.mpr ?_
    intro δ hδ
    filter_upwards [Metric.tendsto_nhds.mp hv δ hδ] with j hj
    intro t
    rw [dist_eq_norm_sub,← map_sub,evolution_norm ev,← dist_eq_norm_sub]
    simpa only [dist_comm] using hj
  apply hun.continuous
  apply Filter.Eventually.frequently
  apply Filter.Eventually.of_forall
  intro j
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (band_evolves ev (clip j) (by positivity) (cut_in_band (cut j) f) t).2.2.continuousAt

theorem uniform_drive (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (hσ : |σ| = 1) (hh : 0 < h) (he : 0 ≤ ε)
    (f : Signal) (k : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖drive U σ h k ε f t‖ ≤ h⁻¹*‖f‖ := by
  rw [drive,wave,norm_smul,norm_smul,rate_norm hσ hh,damp_norm hσ,evolution_norm ev]
  have hb : Real.exp (-(ε*t/h)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg he ht) hh.le))
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hb)
    (by positivity)

/-- Joint continuity for converging energy and nonnegative damping
parameters, proved directly in the physical norm. -/
theorem time_limit {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated] {k e : ι → ℝ} {k₀ ε₀ : ℝ}
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (hσ : |σ| = 1) (hh : 0 < h) (ht : 0 ≤ T)
    {f : Signal} (hc : Continuous (fun t => U t f))
    (hk : Tendsto k L (𝓝 k₀)) (he : Tendsto e L (𝓝 ε₀))
    (hn : ∀ᶠ i in L, 0 ≤ e i) :
    Tendsto (fun i => timePiece U σ h (k i) (e i) 0 T f)
      L (𝓝 (timePiece U σ h k₀ ε₀ 0 T f)) := by
  simp only [timePiece,intervalIntegral.integral_of_le ht]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => h⁻¹*‖f‖) ?_ ?_ (integrable_const _) ?_
  · refine Filter.Eventually.of_forall fun i => ?_
    have hd : Continuous (damp σ h (k i) (e i)) := by unfold damp; fun_prop
    exact ((continuous_const (y := -rate σ h)).smul (hd.smul hc)).aestronglyMeasurable
  · filter_upwards [hn] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hmem
    exact uniform_drive ev hσ hh hi f _ hmem.1.le
  · refine Filter.Eventually.of_forall fun t => ?_
    have hd : Continuous (fun p : ℝ × ℝ => damp σ h p.1 p.2 t) := by
      unfold damp pole
      fun_prop
    have hlim := (hd.tendsto (k₀,ε₀)).comp (hk.prodMk_nhds he)
    exact (tendsto_const_nhds (x := -rate σ h)).smul (hlim.smul (tendsto_const_nhds (x := U t f)))


def shortAverage (U : ℝ → Op) (σ h ε T a b : ℝ) (w : ℝ → ℂ) (f g : Signal) :=
  ∫ k in Ioc a b, w k * inner ℂ g (timePiece U σ h k ε 0 T f)

theorem short_integrable (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (hσ : |σ| = 1) (hh : 0 < h) (ht : 0 ≤ T) (he : 0 ≤ ε)
    {w : ℝ → ℂ} (hw : Continuous w)
    {f : Signal} (hc : Continuous (fun t => U t f)) (g : Signal) :
    IntegrableOn (fun k => w k * inner ℂ g (timePiece U σ h k ε 0 T f)) (Ioc a b) := by
  have hcon : Continuous (fun k => timePiece U σ h k ε 0 T f) := by
    apply continuous_iff_continuousAt.mpr
    intro k
    exact time_limit ev hσ hh ht hc tendsto_id tendsto_const_nhds
      (Filter.Eventually.of_forall fun _ => he)
  exact ((hw.mul (continuous_const.inner hcon)).intervalIntegrable a b).1

theorem short_undamped (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (hσ : |σ| = 1) (hh : 0 < h) (ht : 0 ≤ T)
    {w : ℝ → ℂ} (hw : Continuous w)
    {f : Signal} (hc : Continuous (fun t => U t f)) (g : Signal) (a b : ℝ) :
    Tendsto (fun ε => shortAverage U σ h ε T a b w f g) (𝓝[>] 0)
      (𝓝 (shortAverage U σ h 0 T a b w f g)) := by
  have hi : IntegrableOn (fun k => ‖w k‖*(‖g‖*((h⁻¹*‖f‖)*T))) (Ioc a b) :=
    (hw.intervalIntegrable a b).1.norm.mul_const _
  unfold shortAverage
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · filter_upwards [self_mem_nhdsWithin] with ε he
    have hp : 0 < ε := he
    exact (short_integrable (a := a) (b := b) ev hσ hh ht hp.le hw hc g).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε he
    refine Filter.Eventually.of_forall fun k => ?_
    have hp : 0 < ε := he
    have hbd : ∀ t ∈ uIoc 0 T, ‖drive U σ h k ε f t‖ ≤ h⁻¹*‖f‖ := by
      rw [uIoc_of_le ht]
      exact fun t hmem => uniform_drive ev hσ hh hp.le f k hmem.1.le
    have hb : ‖timePiece U σ h k ε 0 T f‖ ≤ (h⁻¹*‖f‖)*T := by
      simpa only [timePiece,sub_zero,abs_of_nonneg ht] using
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _))) (norm_nonneg _)
  · refine Filter.Eventually.of_forall fun k => ?_
    have ht' : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ε := by
      filter_upwards [self_mem_nhdsWithin] with ε he
      exact (show 0 < ε from he).le
    have hlim := time_limit ev hσ hh ht hc (tendsto_const_nhds (x := k)) ht' hn
    exact tendsto_const_nhds.mul (tendsto_const_nhds.inner hlim)

#print axioms full_continuity
#print axioms uniform_drive
#print axioms time_limit
#print axioms short_integrable
#print axioms short_undamped

end Helmholtz.Nontrapping.WindowCommutators.Stone
end
