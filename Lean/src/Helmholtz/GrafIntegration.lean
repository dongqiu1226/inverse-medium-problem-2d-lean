import Helmholtz.GrafIdentity
import Helmholtz.GrafSeries

/- Passage from pointwise Graf addition to the free-field L² series
of Lemma 3.2. The majorant controls all orders, including the finite head.
The source is in L² on the annulus and need not be bounded. -/
noncomputable section
namespace Helmholtz.Continuation
open MeasureTheory Helmholtz.Bessel

def outgoingFactor : ℂ := Complex.I / 4

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem outgoingFactor_le : ‖outgoingFactor‖ ≤ 1 := by
  rw [outgoingFactor, norm_div, Complex.norm_I, Complex.norm_ofNat]
  norm_num

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem polar_distance (x y : ℂ) :
    ‖(‖y‖ : ℂ) - ‖x‖ * Complex.exp (-(Complex.I * (↑(y.arg - x.arg) : ℂ)))‖ = ‖x - y‖ := by
  have he : ((‖y‖ : ℂ) - ‖x‖ * Complex.exp (-(Complex.I * (↑(y.arg - x.arg) : ℂ)))) *
      Complex.exp (y.arg * Complex.I) = y - x := by
    rw [sub_mul, Complex.norm_mul_exp_arg_mul_I, mul_assoc, ← Complex.exp_add,
      show -(Complex.I * (↑(y.arg - x.arg) : ℂ)) + y.arg * Complex.I =
        x.arg * Complex.I by push_cast; ring, Complex.norm_mul_exp_arg_mul_I]
  have h := congrArg norm he
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_sub_rev y x] at h
  exact h

def kernelAngle (j : ℕ) (x y : ℂ) :=
  outgoingFactor * angularPair j (y.arg - x.arg)

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem kernelAngle_bound (j : ℕ) (x y : ℂ) : ‖kernelAngle j x y‖ ≤ 2 := by
  rw [kernelAngle, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) outgoingFactor_le).trans
    (angularPair_bound _ _)

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem kernelAngle_measurable (j : ℕ) (x : ℂ) : Measurable (kernelAngle j x) := by
  have h : Measurable (fun y : ℂ => ((y.arg - x.arg : ℝ) : ℂ)) :=
    (Complex.measurable_arg.sub measurable_const).complex_ofReal
  by_cases hj : j = 0
  · unfold kernelAngle angularPair
    simp only [if_pos hj]
    exact measurable_const
  · unfold kernelAngle angularPair
    simp only [if_neg hj]
    exact measurable_const.mul (((measurable_const.mul h).cexp).add
      (measurable_const.mul h).neg.cexp)

variable {H : ℝ → ℕ → ℂ} {k C : ℝ}

def grafTerm (H : ℝ → ℕ → ℂ) (k : ℝ) (j : ℕ) (x y : ℂ) :=
  kernelAngle j x y * (J j (k*‖x‖) * H (k*‖y‖) j)

-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem pointwise_graf (hg : PolarGraf H k) {x y : ℂ} (hx : ‖x‖ ≤ 9/8) (hy : 4 ≤ ‖y‖) :
    HasSum (fun j => grafTerm H k j x y) (outgoingFactor * H (k*‖x-y‖) 0) := by
  have h := (hg _ _ (norm_nonneg x) hx hy (y.arg - x.arg)).mul_left outgoingFactor
  rw [polar_distance] at h
  exact h.congr_fun fun j => mul_assoc outgoingFactor (angularPair j (y.arg - x.arg))
    (J j (k*‖x‖) * H (k*‖y‖) j)

/-- No asymptotic assertion about low orders is used in the interchange. -/
-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem graf_majorant (hH : HankelData H k C) (hk : 0 < k) (hC : 0 ≤ C) :
    ∃ d : ℕ → ℝ, Summable d ∧ (∀ j, 0 ≤ d j) ∧
      ∀ j (x y : ℂ), ‖x‖ ≤ 9/8 → 4 ≤ ‖y‖ → ‖y‖ ≤ 5 → ‖grafTerm H k j x y‖ ≤ d j := by
  obtain ⟨hq,hq'⟩ := grafRatio_bounds
  let d := fun j : ℕ => if 16*k < (j : ℝ) then (2*C) * grafRatio^j
    else 2 * (C * (1 + (j : ℝ)/(2*1*k))^j)
  refine ⟨d, ?_, ?_, ?_⟩
  · obtain ⟨N,hN⟩ := exists_nat_gt (16*k)
    apply (summable_nat_add_iff N).mp
    have h := ((hasSum_geometric_of_lt_one hq.le hq').mul_left
      (2*C*grafRatio^N)).summable
    apply h.congr
    intro i
    have hi : 16*k < ((i+N : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
    simp only [d, if_pos hi, pow_add]
    ring
  · intro j
    dsimp only [d]
    split <;> positivity
  · intro j x y hx hy hy'
    rw [grafTerm, norm_mul]
    dsimp only [d]
    split
    next hj =>
      rw [mul_assoc]
      exact mul_le_mul (kernelAngle_bound _ _ _)
        (graf_kernel hH hk le_rfl hj (norm_nonneg x) hx hy hy') (norm_nonneg _) (by norm_num)
    next =>
      refine mul_le_mul (kernelAngle_bound _ _ _) ?_ (norm_nonneg _) (by norm_num)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (J_le_one _ _)).trans
        (hankel_low_orders hH zero_lt_one hk (by simp) hy hy' le_rfl)

variable {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The equality holds in L² of the disk. Values of representatives outside
the disk or outside the source annulus play no role. -/
-- Paper Lemma 3.2, lines 627–662. Classification C (proof for this application).
theorem integrated_graf (hH : HankelData H k C) (hk : 0 < k) (hC : 0 ≤ C)
    (hg : PolarGraf H k) (S : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) (m : ℕ → Lp ℂ 2 ν)
    (annulus : ∀ᵐ y ∂μ, 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 5) (disk : ∀ᵐ x ∂ν, ‖x‖ ≤ 9/8)
    (meas : ∀ j, AEStronglyMeasurable (fun y : ℂ => H (k*‖y‖) j) μ)
    (free : ∀ᵐ x ∂ν, v x = ∫ y, (outgoingFactor * H (k*‖x-y‖) 0) * S y ∂μ)
    (terms : ∀ j, ∀ᵐ x ∂ν, m j x = ∫ y, grafTerm H k j x y * S y ∂μ) :
    HasSum m v := by
  obtain ⟨d,hs,hd,hb⟩ := graf_majorant hH hk hC
  have hi : Integrable (fun y => ‖S y‖) μ := ((Lp.memLp S).integrable (by norm_num)).norm
  have hnorm : Summable (fun j => ‖m j‖) := by
    have hmaj := ((hs.mul_right (Real.sqrt (μ.real Set.univ))).mul_right ‖S‖).mul_right
      (Real.sqrt (ν.real Set.univ))
    refine Summable.of_norm_bounded hmaj ?_
    intro j
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have := hd j
    apply uniform_mode_bound _ (by positivity)
    filter_upwards [disk, terms j] with x hx hj
    rw [hj]
    apply source_mode_bound S _ (hd j)
    filter_upwards [annulus] with y hy using hb j x y hx hy.1 hy.2
  have hsum := Lp.hasSum_coeFn_tsum (f := m) (tsum_enorm_ne_top_iff_summable_norm.2 hnorm)
  suffices ∑' j, m j = v by rw [← this]; exact hnorm.of_norm.hasSum
  apply Lp.ext
  filter_upwards [disk, free, ae_all_iff.2 terms, hsum] with x hx hfree ht hlim
  have hpoint : HasSum (fun j => ∫ y, grafTerm H k j x y * S y ∂μ)
      (∫ y, (outgoingFactor * H (k*‖x-y‖) 0) * S y ∂μ) := by
    refine hasSum_integral_of_dominated_convergence
      (F := fun j y => grafTerm H k j x y * S y)
      (f := fun y => (outgoingFactor * H (k*‖x-y‖) 0) * S y)
      (fun j y => d j * ‖S y‖) ?_ ?_ ?_ ?_ ?_
    · intro j
      exact ((kernelAngle_measurable j x).aestronglyMeasurable.mul
        (aestronglyMeasurable_const.mul (meas j))).mul (Lp.aestronglyMeasurable S)
    · intro j
      filter_upwards [annulus] with y hy
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb j x y hx hy.1 hy.2) (norm_nonneg _)
    · exact Filter.Eventually.of_forall fun y => hs.mul_right _
    · simp_rw [tsum_mul_right]
      exact hi.const_mul _
    · filter_upwards [annulus] with y hy
      exact (pointwise_graf hg hx hy.1).mul_right _
  rw [hfree]
  exact hlim.unique (hpoint.congr_fun fun j => ht j)

#print axioms outgoingFactor_le
#print axioms polar_distance
#print axioms kernelAngle_bound
#print axioms kernelAngle_measurable
#print axioms pointwise_graf
#print axioms graf_majorant
#print axioms integrated_graf
end Helmholtz.Continuation
end
