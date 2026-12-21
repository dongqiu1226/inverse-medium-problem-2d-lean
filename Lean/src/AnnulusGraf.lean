import SignedGraf

/-!
Lemma 3.2 and the real-frequency approximation step of Proposition 3.3.
The angular density is a single finite trigonometric sum chosen before
the target point. All source integrals are ordinary Bochner integrals.
The source can include a complex scalar such as the Green normalization.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology
open Helmholtz.Bessel Helmholtz.Radial.Circle
namespace Helmholtz.Radial.SignedGraf

def incident (k v θ t : ℝ) :=
  Complex.exp (((k*v*Real.cos (t-θ) : ℝ) : ℂ)*Complex.I)

def synthesize (k v θ : ℝ) (g : CircleL2) :=
  (∫ t, incident k v θ t * g t ∂ν) / ((2*π : ℝ) : ℂ)

theorem scalar_mode (k v θ : ℝ) (j : ℤ) :
    (∫ t, incident k v θ t * phase j t ∂ν) / ((2*π : ℝ) : ℂ) = testMode k v θ j := by
  unfold ν
  rw [← intervalIntegral.integral_of_le (by positivity)]
  exact jacobi_anger j (k*v) θ

theorem density_ae (s : Finset ℤ) (b : ℤ → ℂ) :
    ∀ᵐ t ∂ν, partialSum s b t = ∑ j ∈ s, b j * phase j t := by
  have ha (j : ℤ) : ∀ᵐ t ∂ν, (b j • mode j : CircleL2) t = b j * phase j t := by
    filter_upwards [Lp.coeFn_smul (b j) (mode j), mode_ae j] with t ht hu
    rw [ht, Pi.smul_apply, hu, smul_eq_mul]
  filter_upwards [Lp.coeFn_fun_finsetSum s (fun j => b j • mode j),
    ae_all_iff.mpr ha] with t ht hu
  exact ht.trans (Finset.sum_congr rfl (fun j _ => hu j))

theorem finite_synthesis (s : Finset ℤ) (b : ℤ → ℂ) (k v θ : ℝ) :
    synthesize k v θ (partialSum s b) = ∑ j ∈ s, testMode k v θ j * b j := by
  have hi (j : ℤ) : Integrable (fun t => incident k v θ t * phase j t * b j) ν := by
    have hc : Continuous (fun t => incident k v θ t * phase j t * b j) := by
      unfold incident phase
      fun_prop
    change IntegrableOn _ (Ioc 0 (2*π))
    exact (hc.continuousOn.integrableOn_compact
      (isCompact_Icc (a := (0 : ℝ)) (b := 2*π))).mono_set Ioc_subset_Icc_self
  have he : (∫ t, incident k v θ t * partialSum s b t ∂ν) =
      ∫ t, ∑ j ∈ s, incident k v θ t * phase j t * b j ∂ν := by
    apply integral_congr_ae
    filter_upwards [density_ae s b] with t ht
    rw [ht, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [synthesize, he, integral_finsetSum s (fun j _ => hi j), Finset.sum_div]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_mul_const, ← scalar_mode]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  {μ : Measure Ω} {H : Profile} {k C : ℝ} {ρ φ : Ω → ℝ} {f : Ω → ℂ}

def weighted (H : Profile) (k : ℝ) (ρ φ : Ω → ℝ) (f : Ω → ℂ) (j : ℤ) (y : Ω) :=
  sourceMode H k (ρ y) (φ y) j * f y

def moments (μ : Measure Ω) (H : Profile) (k : ℝ) (ρ φ : Ω → ℝ) (f : Ω → ℂ) (j : ℤ) :=
  ∫ y, weighted H k ρ φ f j y ∂μ

def density (μ : Measure Ω) (H : Profile) (k : ℝ) (ρ φ : Ω → ℝ) (f : Ω → ℂ) (N : ℕ) :=
  partialSum (band N) (moments μ H k ρ φ f)

theorem mode_measurable (d : Relations H) (hk : 0 < k) (hρ : Continuous ρ)
    (hr : ∀ y, 4 ≤ ρ y) (hφ : Measurable φ) (j : ℤ) :
    Measurable (fun y => sourceMode H k (ρ y) (φ y) j) := by
  have hc : Continuous (fun y => H j.natAbs (k*ρ y)) := by
    apply (profile_continuous d j.natAbs).comp_continuous (continuous_const.mul hρ)
    intro y
    exact mul_pos hk (by linarith [hr y])
  exact (measurable_const.mul hc.measurable).mul ((phase_cont (-j)).measurable.comp hφ)

theorem weighted_control (d : Relations H) (hk : 0 < k) (hρ : Continuous ρ)
    (hr : ∀ y, 4 ≤ ρ y) (hφ : Measurable φ) (hf : Integrable f μ)
    (hb : ∀ y n, ‖H n (k*ρ y)‖ ≤ cost C k n) (j : ℤ) :
    Integrable (weighted H k ρ φ f j) μ ∧
      ‖moments μ H k ρ φ f j‖ ≤ cost C k j.natAbs * ∫ y, ‖f y‖ ∂μ := by
  have hu (y : Ω) : ‖sourceMode H k (ρ y) (φ y) j‖ ≤ cost C k j.natAbs := by
    rw [source_norm]
    exact hb _ _
  have hi : Integrable (weighted H k ρ φ f j) μ :=
    hf.bdd_mul (mode_measurable d hk hρ hr hφ j).aestronglyMeasurable (.of_forall hu)
  refine ⟨hi,(norm_integral_le_integral_norm _).trans ?_⟩
  rw [← integral_const_mul]
  apply integral_mono hi.norm (hf.norm.const_mul _)
  intro y
  simp only [weighted, norm_mul]
  exact mul_le_mul_of_nonneg_right (hu y) (norm_nonneg _)

theorem density_energy (d : Relations H) (hC : 0 < C) (hk : 0 < k) (hρ : Continuous ρ)
    (hr : ∀ y, 4 ≤ ρ y) (hφ : Measurable φ) (hf : Integrable f μ)
    (hb : ∀ y n, ‖H n (k*ρ y)‖ ≤ cost C k n) (N : ℕ) :
    ‖density μ H k ρ φ f N‖ ^ 2 ≤
      (2*π) * (2*(N:ℝ)+1) * (cost C k N * ∫ y, ‖f y‖ ∂μ)^2 := by
  rw [density, finite_energy, mul_assoc (2*π) (2*(N:ℝ)+1)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _j ∈ band N, (cost C k N * ∫ y, ‖f y‖ ∂μ)^2 := by
      refine Finset.sum_le_sum fun j hj => ?_
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (weighted_control d hk hρ hr hφ hf hb j).2.trans
        (mul_le_mul_of_nonneg_right (cost_mono hC.le hk (in_band.mp hj))
          (integral_nonneg (fun _ => norm_nonneg _)))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, band_size]; push_cast; ring

theorem superposition (d : Relations H) (hk : 0 < k) (hρ : Continuous ρ)
    (hr : ∀ y, 4 ≤ ρ y) (hφ : Measurable φ) (hf : Integrable f μ)
    (hb : ∀ y n, ‖H n (k*ρ y)‖ ≤ cost C k n) (N : ℕ) (v θ : ℝ) :
    Integrable (fun y => approximation H k (ρ y) (φ y) v θ N * f y) μ ∧
    synthesize k v θ (density μ H k ρ φ f N) =
      ∫ y, approximation H k (ρ y) (φ y) v θ N * f y ∂μ := by
  let F := fun j y => testMode k v θ j * weighted H k ρ φ f j y
  have hi (j : ℤ) : Integrable (F j) μ :=
    (weighted_control d hk hρ hr hφ hf hb j).1.const_mul _
  have he : (fun y => approximation H k (ρ y) (φ y) v θ N * f y) =
      fun y => ∑ j ∈ band N, F j y := by
    funext y
    simp only [F, approximation, Finset.sum_mul, product, weighted, mul_assoc]
  rw [he]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  rw [density, finite_synthesis, integral_finsetSum _ (fun j _ => hi j)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact (integral_const_mul _ _).symm

theorem approximation_error (d : Relations H) (hC : 0 < C) (hk : 0 < k) (hρ : Continuous ρ)
    (hr : ∀ y, 4 ≤ ρ y) (hφ : Measurable φ) (hf : Integrable f μ)
    (hb : ∀ y n, ‖H n (k*ρ y)‖ ≤ cost C k n) (N : ℕ) (hN : 16*k ≤ (N : ℝ))
    {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 9/8) (θ : ℝ)
    (G : Ω → ℂ) (hGm : AEStronglyMeasurable G μ)
    (hG : ∀ y, Tendsto (approximation H k (ρ y) (φ y) v θ) atTop (𝓝 (G y))) :
    Integrable (fun y => G y * f y) μ ∧
    ‖(∫ y, G y * f y ∂μ) - synthesize k v θ (density μ H k ρ φ f N)‖ ≤
      remainder C N * ∫ y, ‖f y‖ ∂μ := by
  let V := fun y => approximation H k (ρ y) (φ y) v θ N * f y
  let U := fun y => G y * f y
  obtain ⟨hi,he⟩ := superposition d hk hρ hr hφ hf hb N v θ
  have hu : AEStronglyMeasurable U μ := hGm.mul hf.aestronglyMeasurable
  have hs (y : Ω) : ‖(U-V) y‖ ≤ remainder C N * ‖f y‖ := by
    simp only [Pi.sub_apply, U, V, ← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (kernel_error hC hk hv hv' (hb y) _ _ N hN (hG y)) (norm_nonneg _)
  have hj : Integrable (U-V) μ := (hf.norm.const_mul _).mono'
    (hu.sub hi.aestronglyMeasurable) (.of_forall hs)
  have hu' : Integrable U μ := by simpa only [sub_add_cancel] using
    (hj.add (show Integrable V μ from hi))
  refine ⟨hu',?_⟩
  rw [he]
  change ‖(∫ y, U y ∂μ) - ∫ y, V y ∂μ‖ ≤ _
  rw [← integral_sub hu' hi, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono hj.norm (hf.norm.const_mul _) hs)

/-- C. One density works simultaneously for all target points, with the
same C for all source measures on Ω, all inputs, and all k ≥ a. -/
theorem uniform_synthesis (h : Nicholson H) (d : Relations H) (hrc : Recurrence H)
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℝ) (N : ℕ), a ≤ k → 16*k ≤ (N : ℝ) →
      ∀ (μ : Measure Ω) (ρ φ : Ω → ℝ) (f : Ω → ℂ),
      Continuous ρ → (∀ y, 4 ≤ ρ y) → Measurable φ → Integrable f μ →
      ∃ g : CircleL2,
        ‖g‖ ^ 2 ≤ (2*π) * (2*(N:ℝ)+1) * (cost C k N * ∫ y, ‖f y‖ ∂μ)^2 ∧
        ∀ v θ : ℝ, 0 ≤ v → v ≤ 9/8 → ∀ G : Ω → ℂ, AEStronglyMeasurable G μ →
          (∀ y, Tendsto (approximation H k (ρ y) (φ y) v θ) atTop (𝓝 (G y))) →
          Integrable (fun y => G y * f y) μ ∧
          ‖(∫ y, G y * f y ∂μ) - synthesize k v θ g‖ ≤
            remainder C N * ∫ y, ‖f y‖ ∂μ := by
  obtain ⟨C,hC,hb⟩ := envelope h hrc ha
  refine ⟨C,hC,?_⟩
  intro k N hk hN μ ρ φ f hρ hr hφ hf
  have hb' := fun y => hb k (ρ y) hk (hr y)
  have hk' := ha.trans_le hk
  exact ⟨density μ H k ρ φ f N, density_energy d hC hk' hρ hr hφ hf hb' N,
    fun _ θ hv hv' G hGm hG =>
      approximation_error d hC hk' hρ hr hφ hf hb' N hN hv hv' θ G hGm hG⟩

#print axioms scalar_mode
#print axioms density_ae
#print axioms finite_synthesis
#print axioms mode_measurable
#print axioms weighted_control
#print axioms density_energy
#print axioms superposition
#print axioms approximation_error
#print axioms uniform_synthesis

end Helmholtz.Radial.SignedGraf
end
