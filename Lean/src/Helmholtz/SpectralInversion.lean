import Helmholtz.SpectralConstruction

/-!
# The H^(5/2) inversion remainder (lines 1414–1428)

A sharp radial split suffices for the Sobolev case. We work with disjoint
half-open annuli and sum a convergent geometric majorant. This proves
integrability of the actual Fourier transform before using inversion.
The C^(1,1) case requires a different high-pass argument.
-/
noncomputable section
open MeasureTheory Metric FourierTransform
open scoped ENNReal

namespace Helmholtz.Nontrapping

theorem shell_upper {f : ℂ → ℂ} {s P : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ P)
    (hd : Integrable (density f)) (hi : Integrable (priorDensity s f))
    (hm : (∫ x, priorDensity s f x) ≤ P^2) (j : ℕ) :
    shellNorm f j ≤ P * ((2:ℝ)^j) ^ (-s) := by
  apply (sq_le_sq₀ (show 0 ≤ shellNorm f j from Real.sqrt_nonneg _) (by positivity)).mp
  rw [shell_energy]
  refine le_trans ?_ (l2_tail hs (by positivity : 0 < (2:ℝ)^j) hd hi hm)
  exact setIntegral_mono_set hd.integrableOn (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun _ hx => hx.2)

theorem shell_decay {f : ℂ → ℂ} {P t : ℝ} (hf : Continuous f) (hp : 0 ≤ P)
    (hd : Integrable (density f)) (hi : Integrable (priorDensity (5/2) f))
    (hm : (∫ x, priorDensity (5/2) f x) ≤ P^2)
    (ht : 0 < t) {J : ℕ} (hj : t^2 ≤ (2:ℝ)^J) (i : ℕ) :
    (∫ x in shellSet (J+i), ‖f x‖) ≤
      (2 * Real.sqrt Real.pi * P * (1/t)^3) * (1/2:ℝ)^i := by
  let R := (2:ℝ)^(J+i)
  have hr : 0 < R := by unfold R; positivity
  have hr' : t^2 * (2:ℝ)^i ≤ R := by
    unfold R
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right hj (by positivity)
  have hscale : R * R ^ (-(5/2:ℝ)) ≤ (1/t)^3 * (1/2:ℝ)^i := by
    have he : R * R ^ (-(5/2:ℝ)) = R ^ (-(3/2:ℝ)) := by
      rw [show -(3/2:ℝ) = 1 + -(5/2:ℝ) by norm_num, Real.rpow_add hr, Real.rpow_one]
    have ht' : (t^2) ^ (-(3/2:ℝ)) = (1/t)^3 := by
      rw [← Real.rpow_natCast_mul ht.le,
        show ((2:ℕ):ℝ) * -(3/2:ℝ) = -(3:ℝ) by norm_num, Real.rpow_neg ht.le,
        show t ^ (3:ℝ) = t ^ (3:ℕ) by
          simpa only [Nat.cast_ofNat] using Real.rpow_natCast t 3, one_div, inv_pow]
    have hpow : ((2:ℝ)^i) ^ (-(3/2:ℝ)) ≤ (1/2:ℝ)^i := by
      calc
        _ ≤ ((2:ℝ)^i) ^ (-(1:ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by norm_num)
        _ = _ := by rw [Real.rpow_neg (by positivity), Real.rpow_one, one_div, inv_pow]
    rw [he]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hr' (by norm_num : -(3/2:ℝ) ≤ 0)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ht']
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  refine (shell_mass hf (J+i)).trans ?_
  have h := shell_upper (by norm_num : (0:ℝ) ≤ 5/2) hp hd hi hm (J+i)
  calc
    _ ≤ 2 * Real.sqrt Real.pi * (R * (P * R ^ (-(5/2:ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hr.le) (by positivity)
    _ = (2 * Real.sqrt Real.pi * P) * (R * R ^ (-(5/2:ℝ))) := by ring
    _ ≤ (2 * Real.sqrt Real.pi * P) * ((1/t)^3 * (1/2:ℝ)^i) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by ring

/-- Exact exterior, including the boundary of the open disk. -/
theorem outer_shells (J : ℕ) :
    (⋃ i : ℕ, shellSet (J+i)) = (ball (0:ℂ) ((2:ℝ)^J))ᶜ := by
  ext x
  rw [Set.mem_iUnion, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
  constructor
  · rintro ⟨i,h⟩
    exact (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right J i)).trans (shell_bounds h).1
  · intro h
    have h₁ : 1 ≤ ‖x‖ := (one_le_pow₀ (by norm_num)).trans h
    obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near h₁ (by norm_num : (1:ℝ) < 2)
    have hj : J ≤ m := by
      by_contra! hlt
      exact (h.trans_lt hm').not_ge (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_iff.mpr hlt))
    refine ⟨m-J, ?_⟩
    rw [Nat.add_sub_of_le hj]
    simpa only [shellSet, Set.mem_sdiff, mem_ball, dist_zero_right, not_lt] using And.intro hm' hm

theorem shell_disjoint (J : ℕ) :
    Pairwise (fun i j : ℕ => Disjoint (shellSet (J+i)) (shellSet (J+j))) := by
  have step {i j : ℕ} (h : i < j) : Disjoint (shellSet (J+i)) (shellSet (J+j)) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    have hp : (2:ℝ)^(J+i+1) ≤ (2:ℝ)^(J+j) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact (shell_bounds hx).2.not_ge (hp.trans (shell_bounds hy).1)
  intro i j h
  rcases lt_or_gt_of_ne h with hij | hji
  · exact step hij
  · exact (step hji).symm

#print axioms shell_upper
#print axioms shell_decay
#print axioms outer_shells
#print axioms shell_disjoint


/-- Summability, integrability and the uniform tail are proved together.
There is no use of a real-valued integral outside its integrability range. -/
theorem mass_h52 {f : ℂ → ℂ} {P t : ℝ} (hf : Continuous f) (hp : 0 ≤ P)
    (hd : Integrable (density f)) (hi : Integrable (priorDensity (5/2) f))
    (hm : (∫ x, priorDensity (5/2) f x) ≤ P^2) (ht : 1 ≤ t) :
    Integrable f ∧
      (∫ x, ‖f x‖) ≤ (∫ x in ball (0:ℂ) (2*t^2), ‖f x‖) +
        4 * Real.sqrt Real.pi * P * (1/t)^3 := by
  have ht0 := zero_lt_one.trans_le ht
  have ht1 : 1 ≤ t^2 := one_le_pow₀ ht
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ht1 (by norm_num : (1:ℝ) < 2)
  let J := j+1
  have hupper : (2:ℝ)^J ≤ 2*t^2 := by
    unfold J
    rw [pow_succ]
    linarith only [hj]
  let A := 2 * Real.sqrt Real.pi * P * (1/t)^3
  let m (i : ℕ) := ∫ x in shellSet (J+i), ‖f x‖
  have hm' (i : ℕ) : m i ≤ A * (1/2:ℝ)^i :=
    shell_decay hf hp hd hi hm ht0 hj'.le i
  have hgeo := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hs : Summable m := Summable.of_nonneg_of_le
    (fun i => integral_nonneg fun _ => norm_nonneg _) hm' (hgeo.mul_left A)
  have hshell (i : ℕ) : IntegrableOn f (shellSet (J+i)) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) ((2:ℝ)^(J+i+1)))).mono_set
      (shell_in_ball le_rfl)
  have hext : IntegrableOn f (⋃ i : ℕ, shellSet (J+i)) :=
    integrableOn_iUnion_of_summable_integral_norm hshell hs
  have htail : (∫ x in (ball (0:ℂ) ((2:ℝ)^J))ᶜ, ‖f x‖) ≤
      4 * Real.sqrt Real.pi * P * (1/t)^3 := by
    rw [← outer_shells J, integral_iUnion (fun i => shell_measurable (J+i))
      (shell_disjoint J) hext.norm]
    refine (hs.tsum_le_tsum hm' (hgeo.mul_left A)).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
    unfold A
    ring
  rw [outer_shells] at hext
  have hint : IntegrableOn f (ball (0:ℂ) ((2:ℝ)^J)) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  have hall : Integrable f := by
    simpa only [Set.union_compl_self, integrableOn_univ] using hint.union hext
  refine ⟨hall, ?_⟩
  have hmeas : MeasurableSet (ball (0:ℂ) ((2:ℝ)^J)) := measurableSet_ball
  rw [← integral_add_compl hmeas hall.norm]
  exact add_le_add (setIntegral_mono_set hall.norm.integrableOn
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun _ hx => Metric.ball_subset_ball hupper hx)) htail

/-- Pass from the actual angular profile to the cyclic Fourier
transform used in Mathlib and account for the two-dimensional Jacobian. -/
theorem cyclic_mass {u v : Data.Medium} (hi : Integrable (mediumProfile u v)) :
    Integrable (𝓕 (mediumDifference u v)) ∧
      (∫ x : Plane, ‖𝓕 (mediumDifference u v) x‖) =
        turn⁻¹ * ∫ ξ : ℂ, ‖mediumProfile u v ξ‖ := by
  have ht : 0 < turn := by unfold turn; positivity
  have hi' := (MeasureTheory.integrable_comp chart (mediumProfile u v)).mpr hi
  constructor
  · have h := (hi'.comp_smul ht.ne').smul turn
    refine h.congr (Filter.Eventually.of_forall ?_)
    intro x
    change turn • mediumProfile u v (chart (turn • x)) = _
    rw [mediumProfile, chart.symm_apply_apply, inv_smul_smul₀ ht.ne', smul_inv_smul₀ ht.ne']
  · let G := fun x : Plane => ‖𝓕 (mediumDifference u v) x‖
    have hscale : (∫ x : Plane, G (turn⁻¹ • x)) = turn^2 * ∫ x, G x := by
      have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane) G ht.le
      rw [show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin, smul_eq_mul] at h
      exact h
    have hmass : (∫ ξ : ℂ, ‖mediumProfile u v ξ‖) =
        turn⁻¹ * (turn^2 * ∫ x, G x) := by
      rw [← MeasureTheory.integral_comp chart (fun ξ => ‖mediumProfile u v ξ‖),
        ← hscale, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [mediumProfile, chart.symm_apply_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr ht.le)]
    rw [hmass]
    change (∫ x, G x) = _
    field_simp <;> ring

/-- Pointwise bounds on the continuous representative bound the
essential supremum of the stored difference of L∞ classes. -/
theorem uniform_of_pointwise {u v : Data.Medium} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ x : Plane, ‖mediumDifference u v x‖ ≤ B) :
    Data.uniformError u v ≤ B := by
  have hae : ∀ᵐ x ∂(volume : Measure Plane), ‖(u.linf-v.linf) x‖ ≤ B := by
    filter_upwards [Lp.coeFn_sub u.linf v.linf, u.linf_ae, v.linf_ae] with x hx hu hv
    change (u.linf-v.linf) x = u.linf x - v.linf x at hx
    rw [hx, hu, hv, sub_sub_sub_cancel_right]
    have he : ‖mediumDifference u v x‖ = ‖u.n x - v.n x‖ :=
      Complex.ofRealLI.norm_map _
    exact he.symm.trans_le (h x)
  rw [Data.uniformError, Lp.norm_def, eLpNorm_exponent_top]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound hae)).trans_eq (ENNReal.toReal_ofReal hb)

/-- Inverse transform of the continuous, compactly supported physical
difference. Absolute convergence has already been established. -/
theorem uniform_mass {u v : Data.Medium} (hi : Integrable (mediumProfile u v)) :
    Data.uniformError u v ≤ turn⁻¹ * ∫ ξ : ℂ, ‖mediumProfile u v ξ‖ := by
  obtain ⟨hc,he⟩ := cyclic_mass hi
  rw [← he]
  apply uniform_of_pointwise (integral_nonneg fun _ => norm_nonneg _)
  intro x
  have hcont : Continuous (mediumDifference u v) :=
    Complex.ofRealCLM.continuous.comp (u.cont.sub v.cont)
  rw [← (difference_integrable u v).fourierInv_fourier_eq hc hcont.continuousAt]
  exact VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (-innerₗ Plane) (𝓕 (mediumDifference u v)) x

#print axioms mass_h52
#print axioms cyclic_mass
#print axioms uniform_of_pointwise
#print axioms uniform_mass


/-- The dyadic tail gives a bound for every t≥1. The upper cutoff
restriction in InversionInput is only needed in the later summation. -/
theorem uniform_split_h52 {u v : Data.Medium} {P t : ℝ} (hp : 0 ≤ P)
    (hi : Integrable (priorDensity (5/2) (mediumProfile u v)))
    (hm : (∫ x, priorDensity (5/2) (mediumProfile u v) x) ≤ P^2)
    (ht : 1 ≤ t) :
    Data.uniformError u v ≤ turn⁻¹ *
      ((∫ x in ball (0:ℂ) (2*t^2), ‖mediumProfile u v x‖) +
        4 * Real.sqrt Real.pi * P * (1/t)^3) := by
  obtain ⟨h,hbound⟩ := mass_h52 (profile_continuous u v) hp (medium_plancherel u v).1 hi hm ht
  have hturn : 0 < turn := by unfold turn; positivity
  exact (uniform_mass h).trans (mul_le_mul_of_nonneg_left hbound (by positivity))

theorem inversion_h52 {u v : Data.Medium} {P : ℝ} (hp : 0 ≤ P)
    (hi : Integrable (priorDensity (5/2) (mediumProfile u v)))
    (hm : (∫ x, priorDensity (5/2) (mediumProfile u v) x) ≤ P^2)
    (c Q : ℝ) :
    InversionInput (mediumProfile u v) 3 c Q
      (turn⁻¹ * (1 + 4 * Real.sqrt Real.pi * P)) (Data.uniformError u v) := by
  intro t ht _
  refine (uniform_split_h52 hp hi hm ht).trans ?_
  rw [mul_assoc turn⁻¹]
  have hturn : 0 < turn := by unfold turn; positivity
  have ht0 := zero_lt_one.trans_le ht
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hmass : 0 ≤ ∫ x in ball (0:ℂ) (2*t^2), ‖mediumProfile u v x‖ :=
    integral_nonneg fun _ => norm_nonneg _
  nlinarith only [mul_nonneg (by positivity : 0 ≤ 4 * Real.sqrt Real.pi * P) hmass,
    show 0 ≤ (1/t)^3 by positivity]

/-- Also derive a uniform prior for Q<1 by evaluating the same split
at t=1. The Fourier mass on the disk of radius 2 costs 2√π P. -/
theorem prior_uniform_h52 {u v : Data.Medium} {P : ℝ} (hp : 0 ≤ P)
    (hi : Integrable (priorDensity (5/2) (mediumProfile u v)))
    (hm : (∫ x, priorDensity (5/2) (mediumProfile u v) x) ≤ P^2) :
    Data.uniformError u v ≤ turn⁻¹ * (6 * Real.sqrt Real.pi * P) := by
  have hf := profile_continuous u v
  obtain ⟨hd,he⟩ := medium_plancherel u v
  have h₀ := (prior_bounds (by norm_num : (0:ℝ) ≤ 5/2) hp hi hm).1
  have h₁ : (∫ x in ball (0:ℂ) 2, density (mediumProfile u v) x) ≤ P^2 := by
    refine (setIntegral_le_integral hd (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans ?_
    rw [← he]
    exact pow_le_pow_left₀ (norm_nonneg _) h₀ 2
  have hmass : (∫ x in ball (0:ℂ) 2, ‖mediumProfile u v x‖) ≤ 2 * Real.sqrt Real.pi * P := by
    apply (sq_le_sq₀ (integral_nonneg fun _ => norm_nonneg _) (by positivity)).mp
    refine (disk_cauchy hf (by norm_num : (0:ℝ) < 2) Metric.ball_subset_closedBall).trans ?_
    rw [mul_pow (2 * Real.sqrt Real.pi), mul_pow (2:ℝ) (Real.sqrt Real.pi),
      Real.sq_sqrt Real.pi_pos.le]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  have h := uniform_split_h52 hp hi hm (le_refl 1)
  simp only [one_pow, mul_one, div_one] at h
  have hturn : 0 < turn := by unfold turn; positivity
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hmass]) (by positivity))

#print axioms uniform_split_h52
#print axioms inversion_h52
#print axioms prior_uniform_h52
end Helmholtz.Nontrapping

namespace Helmholtz.Main
open Helmholtz.Data Helmholtz.Nontrapping

/-- The entire prior package for the Sobolev branch follows from one
weighted Fourier estimate. -/
theorem spectral_priors_h52 {S : Set Medium} {P : ℝ} (hp : 0 ≤ P)
    (hi : ∀ u ∈ S, ∀ v ∈ S, Integrable (priorDensity (5/2) (mediumProfile u v)))
    (hm : ∀ u ∈ S, ∀ v ∈ S, (∫ x, priorDensity (5/2) (mediumProfile u v) x) ≤ P^2) :
    SpectralPriors S 3 (5/2) P (turn⁻¹ * (6 * Real.sqrt Real.pi * P))
      (turn⁻¹ * (1 + 4 * Real.sqrt Real.pi * P)) := by
  have hturn : 0 < turn := by unfold turn; positivity
  exact ⟨hp, by positivity,
    fun u hu v hv => prior_uniform_h52 hp (hi u hu v hv) (hm u hu v hv), hi, hm,
    fun u hu v hv c Q _ _ _ => inversion_h52 hp (hi u hu v hv) (hm u hu v hv) c Q⟩

/-- Theorem 1.1, Sobolev branch, conditional only on the spectral H^s
prior and uniform forms of Propositions 3.3 and 4.1. In particular no
Fourier inversion or choice of the penalty is assumed. -/
theorem windows_h52_from_propositions {S : Set Medium} {F : Forward}
    {k₀ K₀ α P : ℝ} (hk : 0 < k₀) (hK : k₀ < K₀) (hα : 0 < α) (hα' : α < 1)
    (hp : 0 ≤ P)
    (hi : ∀ u ∈ S, ∀ v ∈ S, Integrable (priorDensity (5/2) (mediumProfile u v)))
    (hm : ∀ u ∈ S, ∀ v ∈ S, (∫ x, priorDensity (5/2) (mediumProfile u v) x) ≤ P^2)
    (r : RadialBlocks S F)
    (balls : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ C₀ U a : ℝ, 0 ≤ C₀ ∧ 0 < U ∧
      0 < a ∧ BallWindows S F k₀ ρ C₀ U a) :
    WindowConclusion S F k₀ K₀ α (5/2) (3/4) (3/2) :=
  windows_h52 hk hK (uniform_from_propositions hk hK (by norm_num)
    (spectral_priors_h52 hp hi hm) r balls) hα hα'

#print axioms spectral_priors_h52
#print axioms windows_h52_from_propositions
end Helmholtz.Main
end
