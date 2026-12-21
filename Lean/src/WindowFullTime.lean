import WindowSpectralModel

/-!
Section 4.3. Strong energy-cutoff convergence and the exact
finite-time formula on the entire physical Hilbert space. This step
preserves the terminal contribution of the evolution.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {E : Ω → ℝ} {k ε σ h Λ : ℝ}

theorem cut_in_band {P : Op} (hp : Mult Φ (energyMask E Λ) P) (f : Signal) :
    InBand Φ E Λ (P f) := by
  unfold InBand
  filter_upwards [hp f] with x hx
  intro hs
  rw [hx,energyMask,if_neg (not_le.mpr hs),zero_mul]

def tailPair (Φ : Coordinates μ) (E : Ω → ℝ) (f : Signal) (n : ℕ) (x : Ω) :=
  if |E x| ≤ (n:ℝ) then (0:ℂ) else pairDensity Φ f f x

theorem cut_tail_pair {n : ℕ} {P : Op} (hp : Mult Φ (energyMask E n) P)
    (f : Signal) :
    inner ℂ (f-P f) (f-P f) = ∫ x, tailPair Φ E f n x ∂μ := by
  rw [← Φ.inner_map_map (f-P f) (f-P f),L2.inner_def,map_sub]
  refine integral_congr_ae ?_
  filter_upwards [hp f,Lp.coeFn_sub (Φ f) (Φ (P f))] with x hx hs
  change (Φ f - Φ (P f)) x * conj ((Φ f - Φ (P f)) x) = _
  rw [hs,Pi.sub_apply,hx]
  by_cases h : |E x| ≤ (n:ℝ) <;> simp [tailPair,pairDensity,energyMask,h]

theorem cut_strong (hE : Measurable E) {P : ℕ → Op}
    (hp : ∀ n : ℕ, Mult Φ (energyMask E n) (P n)) (f : Signal) :
    Tendsto (fun n => P n f) atTop (𝓝 f) := by
  have hlim : Tendsto (fun n => ∫ x, tailPair Φ E f n x ∂μ) atTop (𝓝 0) := by
    have hz : (0:ℂ) = ∫ _x : Ω, (0:ℂ) ∂μ := by simp
    rw [hz]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖pairDensity Φ f f x‖) ?_ ?_ (density_integrable Φ f f).norm ?_
    · refine Filter.Eventually.of_forall fun n => ?_
      exact (Measurable.ite (measurableSet_le hE.abs measurable_const)
        measurable_const (density_measurable Φ f f)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun n =>
        Filter.Eventually.of_forall fun x => by unfold tailPair; split_ifs <;> simp
    · refine Filter.Eventually.of_forall fun x => ?_
      obtain ⟨N,hN⟩ := exists_nat_gt |E x|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [tailPair,if_pos (hN.le.trans (by exact_mod_cast hn))]
  have hnorm : Tendsto (fun n => ‖f-P n f‖^2) atTop (𝓝 0) := by
    have he (n : ℕ) : ‖f-P n f‖^2 = ‖∫ x, tailPair Φ E f n x ∂μ‖ := by
      rw [← cut_tail_pair (hp n) f,← inner_self_re_eq_norm,inner_self_eq_norm_sq]
    simp_rw [he]
    simpa only [norm_zero] using hlim.norm
  rw [tendsto_iff_dist_tendsto_zero]
  have hdist (n : ℕ) : dist (P n f) f = Real.sqrt (‖f-P n f‖^2) := by
    rw [dist_comm,dist_eq_norm_sub,Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hdist]
  simpa only [Real.sqrt_zero] using hnorm.sqrt


theorem drive_limit {U : ℝ → Op} {v : ℕ → Signal} {f : Signal}
    (hv : Tendsto v atTop (𝓝 f)) (σ h k ε t : ℝ) :
    Tendsto (fun n => drive U σ h k ε (v n) t) atTop
      (𝓝 (drive U σ h k ε f t)) := by
  exact tendsto_const_nhds.smul (tendsto_const_nhds.smul
    (((U t).continuous.tendsto f).comp hv))

theorem piece_limit {U : ℝ → Op} (hσ : |σ| = 1) (hh : 0 < h) (he : 0 ≤ ε)
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t)) (k : ℝ)
    {P Q : ℕ → Op} (hp : ∀ n, ‖P n‖ ≤ 1)
    (cut : ∀ n : ℕ, Mult Φ (energyMask E n) (P n))
    (clip : ∀ n : ℕ, Mult Φ (clipped E n) (Q n))
    (f : Signal) (hv : Tendsto (fun n => P n f) atTop (𝓝 f))
    {T : ℝ} (ht : 0 ≤ T) :
    Tendsto (fun n => timePiece U σ h k ε 0 T (P n f)) atTop
      (𝓝 (timePiece U σ h k ε 0 T f)) := by
  simp only [timePiece,intervalIntegral.integral_of_le ht]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => h⁻¹ * ‖f‖) ?_ ?_ (integrable_const _) ?_
  · exact Filter.Eventually.of_forall fun n =>
      (drive_continuous ev (clip n) (by positivity) (cut_in_band (cut n) f) k ε).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun n => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hmem
    have hpn : ‖P n f‖ ≤ ‖f‖ := ((P n).le_opNorm f).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hp n))
    have hd : ‖damp σ h k ε t‖ ≤ 1 := by
      rw [damp_norm hσ,Real.exp_le_one_iff]
      exact neg_nonpos.mpr (div_nonneg (mul_nonneg he hmem.1.le) hh.le)
    rw [drive,wave,norm_smul,norm_smul,rate_norm hσ hh,evolution_norm ev]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (norm_nonneg _) hd).trans hpn) (by positivity)
  · exact Filter.Eventually.of_forall fun t => drive_limit hv _ _ _ _ t

theorem finite_time_full (onto : Function.Surjective Φ) (hE : Measurable E)
    {U : ℝ → Op} {R : Op} (hσ : |σ| = 1) (hh : 0 < h) (he : 0 < ε)
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (rep : Mult Φ (symbol E σ k ε) R)
    (f : Signal) {T : ℝ} (ht : 0 ≤ T) :
    R f = timePiece U σ h k ε 0 T f + wave U σ h k ε (R f) T := by
  choose P Q hp cut hq clip using fun n : ℕ => spectral_cutoffs onto hE n (by positivity)
  have hv := cut_strong hE cut f
  have hpiece := piece_limit hσ hh he.le ev k hp cut clip f hv ht
  have hR := (R.continuous.tendsto f).comp hv
  have hterm : Tendsto (fun n => wave U σ h k ε (R (P n f)) T) atTop
      (𝓝 (wave U σ h k ε (R f) T)) :=
    tendsto_const_nhds.smul (((U T).continuous.tendsto (R f)).comp hR)
  refine tendsto_nhds_unique hR ((hpiece.add hterm).congr' ?_)
  exact Filter.Eventually.of_forall fun n =>
    (finite_time hσ he ev (clip n) (by positivity) rep (cut_in_band (cut n) f) T).symm

theorem finite_time_spectral (onto : Function.Surjective Φ) (hE : Measurable E)
    (hσ : |σ| = 1) (hh : 0 < h) :
    ∃ (U : ℝ → Op) (R : ℝ → ℝ → Op),
      (∀ t, Mult Φ (phase E (σ*t) h) (U t)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ k, ‖R ε k‖ ≤ ε⁻¹ ∧
        (∀ f v : Signal, spectralGraph Φ E v (f + pole σ k ε • v) ↔ R ε k f = v) ∧
        ∀ f : Signal, ∀ T : ℝ, 0 ≤ T →
          R ε k f = timePiece U σ h k ε 0 T f + wave U σ h k ε (R ε k f) T := by
  obtain ⟨U,ev⟩ := spectral_flow onto hE σ h
  obtain ⟨R,hr⟩ := spectral_resolvents onto hE hσ
  refine ⟨U,R,ev,?_⟩
  intro ε he k
  have rep := hr ε he k
  exact ⟨resolvent_norm hσ he rep,resolvent_iff hσ he rep,
    fun f T ht => finite_time_full onto hE hσ hh he ev rep f ht⟩

#print axioms cut_in_band
#print axioms cut_tail_pair
#print axioms cut_strong
#print axioms drive_limit
#print axioms piece_limit
#print axioms finite_time_full
#print axioms finite_time_spectral

end Helmholtz.Nontrapping.WindowCommutators.Stone
end
