import Helmholtz.Herglotz

/- Build GrafModes with no abstract synthesis, orthogonality, or L² addition
hypothesis. The remaining free-field input is the actual Green integral. -/
noncomputable section
namespace Helmholtz.Continuation.GrafDensity
open MeasureTheory Helmholtz.Bessel

variable {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {H : ℝ → ℕ → ℂ} {k C : ℝ}

def coefficient (H : ℝ → ℕ → ℂ) (k : ℝ) (S : Lp ℂ 2 μ) (j : ℕ) (s : Bool) :=
  ∫ y, (phase j s y * H (k*‖y‖) j) * S y ∂μ

def part (H : ℝ → ℕ → ℂ) (k : ℝ) (S : Lp ℂ 2 μ) (j : ℕ) (s : Bool) (x y : ℂ) :=
  (weight j s x y * (J j (k*‖x‖) * H (k*‖y‖) j)) * S y

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem part_formula (S : Lp ℂ 2 μ) (j : ℕ) (s : Bool) (x y : ℂ) :
    part H k S j s x y =
      ((phase j s y * H (k*‖y‖) j) * S y) *
        (Complex.I ^ j * J j (k*‖x‖) * oscillator j s x.arg) := by
  unfold part weight
  ring

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem part_integrable (S : Lp ℂ 2 μ) (j : ℕ) (s : Bool) (x : ℂ)
    (hH : HankelData H k C) (hk : 0 < k) (hC : 0 ≤ C)
    (annulus : ∀ᵐ y ∂μ, 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 5)
    (meas : ∀ j, AEStronglyMeasurable (fun y : ℂ => H (k*‖y‖) j) μ) :
    Integrable (part H k S j s x) μ := by
  have hi : Integrable (fun y => (phase j s y * H (k*‖y‖) j) * S y) μ := by
    let b := C * (1 + (j : ℝ) / (2*1*k))^j
    refine (((Lp.memLp S).integrable (by norm_num)).norm.const_mul (2*b)).mono'
      (((phase_measurable j s).aestronglyMeasurable.mul (meas j)).mul
        (Lp.aestronglyMeasurable S)) ?_
    filter_upwards [annulus] with y hy
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (phase_bound _ _ _) (hankel_low_orders hH zero_lt_one hk (by simp)
        hy.1 hy.2 (le_refl j)) (norm_nonneg _) (by norm_num)) (norm_nonneg _)
  exact (hi.mul_const (Complex.I ^ j * J j (k*‖x‖) * oscillator j s x.arg)).congr
    (Filter.Eventually.of_forall fun y => (part_formula S j s x y).symm)

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem single_part (S : Lp ℂ 2 μ) (j : ℕ) (s : Bool) :
    ∀ᵐ x ∂ν, herglotz ν k (coefficient H k S j s • basis (frequency j s)) x =
      ∫ y, part H k S j s x y ∂μ := by
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul (coefficient H k S j s) (herglotz ν k (basis (frequency j s))),
    herglotz_basis ν k j s] with x hx hm
  rw [hx, Pi.smul_apply, smul_eq_mul, hm, coefficient, ← integral_mul_const]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => (part_formula S j s x y).symm)

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem synthesis (S : Lp ℂ 2 μ) (hH : HankelData H k C) (hk : 0 < k) (hC : 0 ≤ C)
    (annulus : ∀ᵐ y ∂μ, 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 5)
    (meas : ∀ j, AEStronglyMeasurable (fun y : ℂ => H (k*‖y‖) j) μ)
    (j : ℕ) :
    ∀ᵐ x ∂ν, herglotz ν k (pair basis (coefficient H k S) j) x =
      ∫ y, grafTerm H k j x y * S y ∂μ := by
  let a := coefficient H k S
  by_cases hj : j = 0
  · rw [pair, if_pos hj]
    filter_upwards [single_part (ν := ν) (H := H) (k := k) S j true] with x hx
    change herglotz ν k (a j true • basis (frequency j true)) x = _
    refine hx.trans (integral_congr_ae ?_)
    filter_upwards with y
    rw [grafTerm, combine_angles, if_pos hj]
    rfl
  · rw [pair, if_neg hj, map_add]
    filter_upwards [Lp.coeFn_add (herglotz ν k (a j true • basis (frequency j true)))
      (herglotz ν k (a j false • basis (frequency j false))),
      single_part (ν := ν) (H := H) (k := k) S j true,
      single_part (ν := ν) (H := H) (k := k) S j false] with x hx hplus hminus
    refine hx.trans ?_
    rw [Pi.add_apply]
    refine (congrArg₂ (· + ·) hplus hminus).trans ?_
    rw [← integral_add (part_integrable S j true x hH hk hC annulus meas)
      (part_integrable S j false x hH hk hC annulus meas)]
    apply integral_congr_ae
    filter_upwards with y
    rw [grafTerm, combine_angles, if_neg hj, part, part]
    ring

/-- Construction for normalized arc measure. The factor 2 works for the
source phases and for the paired oscillators simultaneously. -/
def fourierModes (S : Lp ℂ 2 μ) (v : Lp ℂ 2 ν)
    (hH : HankelData H k C) (hk : 0 < k) (hC : 0 ≤ C) (hg : PolarGraf H k)
    (annulus : ∀ᵐ y ∂μ, 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 5) (disk : ∀ᵐ x ∂ν, ‖x‖ ≤ 9/8)
    (meas : ∀ j, AEStronglyMeasurable (fun y : ℂ => H (k*‖y‖) j) μ)
    (free : ∀ᵐ x ∂ν, v x = ∫ y, (outgoingFactor * H (k*‖x-y‖) 0) * S y ∂μ) :
    GrafModes μ ν Density S v (herglotz ν k) H k 2 where
  ringSupport := annulus
  diskSupport := disk
  density := pair basis (coefficient H k S)
  mode := fun j => herglotz ν k (pair basis (coefficient H k S) j)
  phase := phase
  angular := kernelAngle
  orth := pair_orth basis_orthonormal _
  hphase := fun j s => Filter.Eventually.of_forall (phase_bound j s)
  hangular := fun j => Filter.Eventually.of_forall fun x =>
    Filter.Eventually.of_forall (kernelAngle_bound j x)
  coefficients := pair_norm basis_orthonormal (coefficient H k S)
  modeRep := synthesis S hH hk hC annulus meas
  synthesis := fun _ => rfl
  addition := integrated_graf hH hk hC hg S v _ annulus disk meas free
    (synthesis S hH hk hC annulus meas)

#print axioms part_formula
#print axioms part_integrable
#print axioms single_part
#print axioms synthesis
#print axioms fourierModes
end Helmholtz.Continuation.GrafDensity
end
