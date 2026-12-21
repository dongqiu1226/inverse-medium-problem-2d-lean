import Mathlib
import Helmholtz.Cutoff
import Helmholtz.Radius

/-!
# Analytic continuation for two-dimensional inverse scattering

Line numbers refer to source/main.tex (SHA256 prefix cfca6635c71180da).
The PDE inputs are *hypotheses*. In particular we do not postulate a
resolvent, an elliptic estimate, a Herglotz approximation or any inverse
scattering conclusion as a global axiom.
-/

noncomputable section
namespace Helmholtz.Continuation

open MeasureTheory FourierTransform
open scoped ComplexConjugate

section Hilbert

variable {D Y Z : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]

/-- Lines 600–606. Time Plancherel with a Hilbert-valued right side. The
frequency estimate, including the commutator terms, remains an input. -/
theorem time_plancherel {Y' : Type*}
    [NormedAddCommGroup Y'] [InnerProductSpace ℂ Y'] [CompleteSpace Y']
    (u : Lp (α := ℝ) Y 2) (f : Lp (α := ℝ) Y' 2) {C d : ℝ}
    (h : ‖𝓕 u‖ ≤ C * (‖𝓕 f‖ + d)) :
    ‖u‖ ≤ C * (‖f‖ + d) := by
  simpa only [Lp.norm_fourier_eq] using h

/-- Lines 604–606, with r = √T. Only a positive lower bound for T
relative to the observability constant is used in the absorption. -/
theorem absorb_energy {r C E F : ℝ} (hr : 0 < r)
    (hE : 0 ≤ E) (hT : 2 * C ≤ r ^ 2)
    (h : r * E ≤ C * (r ^ 2 * F + E / r)) :
    E ≤ 2 * C * r * F := by
  have hsmall : 2 * C * (E / r) ≤ r * E := by
    rw [← mul_div_assoc, div_le_iff₀ hr]
    nlinarith only [mul_le_mul_of_nonneg_right hT hE]
  apply le_of_mul_le_mul_left _ hr
  nlinarith only [h, hsmall]

/-- Lines 608–613. W is the wave operator on a vector space D of tests.
The functional is constructed on its actual range. Injectivity and closed
range of W are not required. The norm is preserved first by Hahn–Banach,
then by Fréchet–Riesz. The pairing is antilinear in the first argument. -/
theorem represent_on_range
    (W : D →ₗ[ℂ] Y) (ℓ : D →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ φ, ‖ℓ φ‖ ≤ C * ‖W φ‖) :
    ∃ p : Y, ‖p‖ ≤ C ∧ ∀ φ, inner ℂ p (W φ) = ℓ φ := by
  have hk : LinearMap.ker W ≤ LinearMap.ker ℓ := by
    intro φ hφ
    have h0 : W φ = 0 := LinearMap.mem_ker.mp hφ
    have hh := bound φ
    rw [h0, norm_zero, mul_zero] at hh
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp hh)
  let L : LinearMap.range W →ₗ[ℂ] ℂ :=
    ((LinearMap.ker W).liftQ ℓ hk).comp W.quotKerEquivRange.symm.toLinearMap
  have hL (φ : D) (hφ : W φ ∈ LinearMap.range W) :
      L ⟨W φ, hφ⟩ = ℓ φ := by
    change (LinearMap.ker W).liftQ ℓ hk (W.quotKerEquivRange.symm ⟨W φ, hφ⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image] <;> rfl
  have hnorm : ∀ x : LinearMap.range W, ‖L x‖ ≤ C * ‖x‖ := by
    rintro ⟨_, ⟨φ, rfl⟩⟩
    exact (congrArg norm (hL φ ⟨φ, rfl⟩)).le.trans (bound φ)
  obtain ⟨g, hg, hgn⟩ :=
    exists_extension_norm_eq (LinearMap.range W) (L.mkContinuous C hnorm)
  refine ⟨(InnerProductSpace.toDual ℂ Y).symm g, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hgn]
    exact L.mkContinuous_norm_le hC hnorm
  · intro φ
    have hφ : W φ ∈ LinearMap.range W := ⟨φ, rfl⟩
    rw [InnerProductSpace.toDual_symm_apply]
    exact (hg ⟨W φ, hφ⟩).trans (hL φ hφ)

/-- Lines 606–614. From the terminal estimate to the actual transposed
identity for every test. To obtain the paper's bilinear convention take
H here to be the conjugate of the paper's H, and conjugate the output p. -/
theorem terminal_representation
    (W : D →ₗ[ℂ] Y) (J : D →ₗ[ℂ] Z) (H : Z) {C : ℝ} (hC : 0 ≤ C)
    (terminal : ∀ φ, ‖J φ‖ ≤ C * ‖W φ‖) :
    ∃ p : Y, ‖p‖ ≤ C * ‖H‖ ∧ ∀ φ, inner ℂ p (W φ) = inner ℂ H (J φ) := by
  let ℓ : D →ₗ[ℂ] ℂ := (innerSL ℂ H).toLinearMap.comp J
  refine represent_on_range W ℓ (mul_nonneg hC (norm_nonneg H)) ?_
  intro φ
  change ‖inner ℂ H (J φ)‖ ≤ _
  calc
    _ ≤ ‖H‖ * ‖J φ‖ := norm_inner_le_norm _ _
    _ ≤ ‖H‖ * (C * ‖W φ‖) :=
      mul_le_mul_of_nonneg_left (terminal φ) (norm_nonneg _)
    _ = C * ‖H‖ * ‖W φ‖ := by ring

/-- Lines 615–620. A represents −Δ and B multiplication by n. Both may
take values in a distribution space distinct from the domain of the fields. -/
theorem helmholtz_cancellation {X T : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup T] [Module ℂ T]
    (A B : X →ₗ[ℂ] T) (H : X) (V : ℂ → X)
    (harmonic : A H = 0)
    (residual : ∀ z, A (V z) - z ^ 2 • B (V z) = (Complex.I * z) • B H) :
    let U := fun z : ℂ => H - (Complex.I * z) • V z
    U 0 = H ∧ ∀ z, A (U z) - z ^ 2 • B (U z) = 0 := by
  refine ⟨by simp, ?_⟩
  intro z
  change A (H - (Complex.I * z) • V z) -
    z ^ 2 • B (H - (Complex.I * z) • V z) = 0
  rw [map_sub, map_smul, harmonic, map_sub, map_smul,
      sub_eq_iff_eq_add.mp (residual z), smul_add, smul_sub, smul_smul,
      show Complex.I * z * (Complex.I * z) = -(z ^ 2) by
        rw [show Complex.I * z * (Complex.I * z) = Complex.I ^ 2 * z ^ 2 by ring,
          Complex.I_sq, neg_one_mul],
      neg_smul, smul_comm (Complex.I * z) (z ^ 2)]
  abel

end Hilbert

#print axioms time_plancherel
#print axioms absorb_energy
#print axioms represent_on_range
#print axioms terminal_representation
#print axioms helmholtz_cancellation

section Interpolation

open Finset Metric

/-- The scalar Lagrange coefficient for evaluation at zero. -/
def weight (s : Finset ℕ) (v : ℕ → ℂ) (i : ℕ) : ℂ :=
  (Lagrange.basis s v i).eval 0

/-- The nodal quotient ω(0)/ω(z) in lines 716–721. -/
def ratio (s : Finset ℕ) (v : ℕ → ℂ) (z : ℂ) : ℂ :=
  (Lagrange.nodal s v).eval 0 / (Lagrange.nodal s v).eval z

/-- Lines 708–722. Partial fractions for the interpolated Cauchy kernel.
Both evaluation points must be disjoint from the nodes. -/
theorem kernel_identity
    {s : Finset ℕ} {v : ℕ → ℂ} (hs : s.Nonempty)
    (hv : Set.InjOn v s) (h0 : ∀ i ∈ s, 0 ≠ v i)
    {z : ℂ} (hz : z ≠ 0) (hzz : ∀ i ∈ s, z ≠ v i) (w : ℂ) :
    z⁻¹ * w - ∑ i ∈ s, weight s v i * ((z - v i)⁻¹ * w) =
      ratio s v z * (z⁻¹ * w) := by
  have hω := Lagrange.eval_nodal_not_at_node hzz
  have sumL (t : ℂ) : ∑ i ∈ s, (Lagrange.basis s v i).eval t = 1 := by
    rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis hv hs, Polynomial.eval_one]
  have step (i : ℕ) (hi : i ∈ s) :
      weight s v i * ((z - v i)⁻¹ * w) =
        ((Lagrange.basis s v i).eval 0 -
          ratio s v z * (Lagrange.basis s v i).eval z) * (z⁻¹ * w) := by
    unfold weight ratio
    rw [Lagrange.eval_basis_not_at_node hi (h0 i hi),
        Lagrange.eval_basis_not_at_node hi (hzz i hi)]
    have hi0 : v i ≠ 0 := (h0 i hi).symm
    have hiz : z - v i ≠ 0 := sub_ne_zero.mpr (hzz i hi)
    rw [zero_sub]
    field_simp [hω, hi0, hiz, hz] <;> ring
  rw [sum_congr rfl step, ← sum_mul, sum_sub_distrib, ← mul_sum,
      sumL 0, sumL z]
  ring

/-- Upper bound for the nodal quotient on the integration circle.
It incurs one factor K/(R−K) per node, including the last node. -/
theorem ratio_bound {s : Finset ℕ} {v : ℕ → ℂ} {K R : ℝ}
    (hK : 0 ≤ K) (hR : K < R) (hnode : ∀ i ∈ s, ‖v i‖ ≤ K)
    {z : ℂ} (hz : ‖z‖ = R) :
    ‖ratio s v z‖ ≤ (K / (R - K)) ^ s.card := by
  unfold ratio
  rw [Lagrange.eval_nodal, Lagrange.eval_nodal, ← prod_div_distrib, norm_prod]
  calc
    _ ≤ ∏ _i ∈ s, K / (R - K) := by
      refine prod_le_prod (fun _ _ => norm_nonneg _) ?_
      intro i hi
      have hdist : R - K ≤ ‖z - v i‖ :=
        calc
          _ ≤ ‖z‖ - ‖v i‖ := by rw [hz]; exact sub_le_sub_left (hnode i hi) _
          _ ≤ ‖z - v i‖ := norm_sub_norm_le _ _
      rw [norm_div, zero_sub, norm_neg]
      exact div_le_div₀ hK (hnode i hi) (sub_pos.mpr hR) hdist
    _ = _ := prod_const _

/-- Line 716. The remainder identity is proved by integrating the
pointwise partial fractions and applying Cauchy's formula at all nodes. -/
theorem cauchy_remainder
    {s : Finset ℕ} {v : ℕ → ℂ} (hs : s.Nonempty)
    (hv : Set.InjOn v s) (h0 : ∀ i ∈ s, 0 ≠ v i)
    {R : ℝ} (hR : 0 < R) (hnode : ∀ i ∈ s, ‖v i‖ < R)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    F 0 - ∑ i ∈ s, weight s v i * F (v i) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        circleIntegral (fun z => ratio s v z * (z⁻¹ * F z)) 0 R := by
  let k := fun a z : ℂ => (z - a)⁻¹ * F z
  let t := fun (i : ℕ) (z : ℂ) => weight s v i * k (v i) z
  have hzR {z : ℂ} (hz : z ∈ sphere (0 : ℂ) R) : ‖z‖ = R := by
    simpa only [mem_sphere, dist_zero_right] using hz
  have hne {z a : ℂ} (hz : z ∈ sphere (0 : ℂ) R) (ha : ‖a‖ < R) : z ≠ a := by
    rintro rfl
    exact ha.ne (hzR hz)
  have hz0 : ‖(0 : ℂ)‖ < R := by simpa using hR
  have hkc (a : ℂ) (ha : ‖a‖ < R) : ContinuousOn (k a) (sphere 0 R) := by
    exact ((continuousOn_id.sub continuousOn_const).inv₀
      (fun _ hz => sub_ne_zero.mpr (hne hz ha))).mul hF.continuous.continuousOn
  have htc (i : ℕ) (hi : i ∈ s) : ContinuousOn (t i) (sphere 0 R) :=
    continuousOn_const.mul (hkc _ (hnode i hi))
  have hsum : ContinuousOn (fun z => ∑ i ∈ s, t i z) (sphere 0 R) :=
    continuousOn_finsetSum s htc
  have hint :
      circleIntegral (fun z => ratio s v z * (z⁻¹ * F z)) 0 R =
        circleIntegral (k 0) 0 R - ∑ i ∈ s, weight s v i * circleIntegral (k (v i)) 0 R := by
    calc
      _ = circleIntegral (fun z => k 0 z - ∑ i ∈ s, t i z) 0 R := by
        apply circleIntegral.integral_congr hR.le
        intro z hz
        simpa only [t, k, sub_zero] using
          (kernel_identity hs hv h0 (hne hz hz0) (fun i hi => hne hz (hnode i hi)) (F z)).symm
      _ = _ := by
        rw [circleIntegral.integral_sub ((hkc _ hz0).circleIntegrable hR.le)
          (hsum.circleIntegrable hR.le),
          circleIntegral.integral_fun_sum (f := t) (s := s)
            (fun i hi => (htc i hi).circleIntegrable hR.le)]
        simp only [t, circleIntegral.integral_const_mul]
  have hc (a : ℂ) (ha : ‖a‖ < R) :
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * circleIntegral (k a) 0 R = F a := by
    have hball : a ∈ ball (0 : ℂ) R := by simpa only [mem_ball, dist_zero_right] using ha
    have hdiff : DiffContOnCl ℂ F (ball (0 : ℂ) R) := hF.diffContOnCl
    simpa only [smul_eq_mul, k] using
      hdiff.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hball
  rw [hint, smul_eq_mul, mul_sub, hc _ hz0, mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [mul_left_comm, hc _ (hnode i hi)]

/-- Lines 716–722. Exact Cauchy–Lagrange remainder bound for *arbitrary*
entire scalar functions. All geometry and boundary assumptions are visible. -/
theorem interpolation_error
    {s : Finset ℕ} {v : ℕ → ℂ} (hs : s.Nonempty)
    (hv : Set.InjOn v s) (h0 : ∀ i ∈ s, 0 ≠ v i)
    {K R B : ℝ} (hK : 0 ≤ K) (hR : K < R)
    (hnode : ∀ i ∈ s, ‖v i‖ ≤ K)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hc : ∀ z : ℂ, ‖z‖ = R → ‖F z‖ ≤ B) :
    ‖F 0 - ∑ i ∈ s, weight s v i * F (v i)‖ ≤
      (K / (R - K)) ^ s.card * B := by
  have hR0 := hK.trans_lt hR
  have hq : 0 ≤ (K / (R - K)) ^ s.card := pow_nonneg
    (div_nonneg hK (sub_nonneg.mpr hR.le)) _
  rw [cauchy_remainder hs hv h0 hR0 (fun i hi => (hnode i hi).trans_lt hR) hF]
  calc
    _ ≤ R * ((K / (R - K)) ^ s.card * (R⁻¹ * B)) := by
      apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR0.le
      intro z hz
      have hn : ‖z‖ = R := by simpa only [mem_sphere, dist_zero_right] using hz
      rw [norm_mul, norm_mul, norm_inv, hn]
      exact mul_le_mul (ratio_bound hK hR hnode hn)
        (mul_le_mul_of_nonneg_left (hc z hn) (inv_nonneg.mpr hR0.le))
        (mul_nonneg (inv_nonneg.mpr hR0.le) (norm_nonneg _)) hq
    _ = _ := by field_simp <;> ring

#print axioms kernel_identity
#print axioms ratio_bound
#print axioms cauchy_remainder
#print axioms interpolation_error

/-- Lines 710–713. The exact product of distances in the punctured grid. -/
theorem grid_product {i N : ℕ} (hi : i ≤ N) :
    ∏ j ∈ (range (N+1)).erase i, Nat.dist i j = i.factorial * (N-i).factorial := by
  have hs : (range (N+1)).erase i = range i ∪ Ico (i+1) (N+1) := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hd : Disjoint (range i) (Ico (i+1) (N+1)) := by
    refine disjoint_left.mpr fun j hj hj' => ?_
    rw [mem_range] at hj
    rw [mem_Ico] at hj'
    omega
  have hl : ∏ j ∈ range i, Nat.dist i j = i.factorial := by
    calc
      _ = ∏ j ∈ range i, (i - j) :=
        prod_congr rfl fun j hj => Nat.dist_eq_sub_of_le_right (mem_range.mp hj).le
      _ = i.factorial := (Nat.descFactorial_eq_prod_range i i).symm.trans
        (Nat.descFactorial_self i)
  have hr : ∏ j ∈ Ico (i+1) (N+1), Nat.dist i j = (N-i).factorial := by
    rw [prod_Ico_eq_prod_range, show N + 1 - (i + 1) = N - i by omega]
    calc
      _ = ∏ j ∈ range (N-i), (j + 1) := by
        refine prod_congr rfl fun j _ => ?_
        rw [Nat.dist_eq_sub_of_le (by omega : i ≤ i + 1 + j)]
        omega
      _ = _ := prod_range_add_one_eq_factorial _
  rw [hs, prod_union hd, hl, hr]

/-- Lines 710–713. Pointwise coefficient estimate, with complex nodes. -/
theorem weight_bound {v : ℕ → ℂ} {i N : ℕ} {K ρ : ℝ}
    (hK : 0 ≤ K) (hρ : 0 < ρ) (hi : i ∈ range (N+1))
    (hnode : ∀ j ∈ range (N+1), ‖v j‖ ≤ K)
    (hsep : ∀ j ∈ range (N+1), ρ * (Nat.dist i j : ℝ) ≤ ‖v i - v j‖) :
    ‖weight (range (N+1)) v i‖ ≤
      (K / ρ) ^ N / ((i.factorial : ℝ) * ((N-i).factorial : ℝ)) := by
  let s := (range (N+1)).erase i
  have hcard : s.card = N := by
    simp only [s, card_erase_of_mem hi, card_range, Nat.add_sub_cancel]
  have hdist : ∏ j ∈ s, (Nat.dist i j : ℝ) =
      (i.factorial : ℝ) * ((N-i).factorial : ℝ) := by
    unfold s
    exact_mod_cast grid_product (Nat.le_of_lt_succ (mem_range.mp hi))
  have form : weight (range (N+1)) v i =
      ∏ j ∈ s, -v j / (v i - v j) := by
    simp only [s, weight, Lagrange.basis, Polynomial.eval_prod,
      Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, zero_sub, div_eq_inv_mul]
  rw [form, norm_prod]
  calc
    _ ≤ ∏ j ∈ s, K / (ρ * (Nat.dist i j : ℝ)) := by
      refine prod_le_prod (fun _ _ => norm_nonneg _) ?_
      intro j hj
      obtain ⟨hji, hj'⟩ := mem_erase.mp hj
      have hd : 0 < (Nat.dist i j : ℝ) := by exact_mod_cast Nat.dist_pos_of_ne hji.symm
      rw [norm_div, norm_neg]
      exact div_le_div₀ hK (hnode _ hj') (mul_pos hρ hd) (hsep _ hj')
    _ = _ := by
      rw [prod_div_distrib, prod_mul_distrib, prod_const, prod_const,
        hcard, hdist, div_pow]
      simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

/-- Line 713. The binomial identity avoids Stirling asymptotics. -/
theorem factorial_sum (N : ℕ) (x : ℝ) :
    ∑ i ∈ range (N+1), x ^ N / ((i.factorial : ℝ) * ((N-i).factorial : ℝ)) =
      (2 * x) ^ N / (N.factorial : ℝ) := by
  have hchoose : ∑ i ∈ range (N+1), (N.choose i : ℝ) = 2 ^ N := by
    exact_mod_cast Nat.sum_range_choose N
  calc
    _ = ∑ i ∈ range (N+1), (N.choose i : ℝ) * (x ^ N / (N.factorial : ℝ)) := by
      refine sum_congr rfl fun i hi => ?_
      have hfac : (N.choose i : ℝ) * i.factorial * (N-i).factorial = N.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
      have ha : 0 < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hb : 0 < ((N-i).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hc : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      rw [← mul_div_assoc, div_eq_div_iff (mul_pos ha hb).ne' hc.ne', ← hfac]
      ring
    _ = _ := by rw [← sum_mul, hchoose, mul_pow]; ring

/-- Lines 710–715. Sum of absolute Lagrange coefficients. At the paper's
spacing, 2K/ρ = 4(N+1)/(1−α), so the bound is exponential in N. -/
theorem total_weight {v : ℕ → ℂ} {N : ℕ} {K ρ : ℝ}
    (hK : 0 ≤ K) (hρ : 0 < ρ)
    (hnode : ∀ j ∈ range (N+1), ‖v j‖ ≤ K)
    (hsep : ∀ i ∈ range (N+1), ∀ j ∈ range (N+1),
      ρ * (Nat.dist i j : ℝ) ≤ ‖v i - v j‖) :
    ∑ i ∈ range (N+1), ‖weight (range (N+1)) v i‖ ≤ Real.exp (2 * (K / ρ)) := by
  calc
    _ ≤ ∑ i ∈ range (N+1), (K / ρ) ^ N /
        ((i.factorial : ℝ) * ((N-i).factorial : ℝ)) :=
      sum_le_sum fun i hi => weight_bound hK hρ hi hnode (hsep i hi)
    _ = _ := factorial_sum N (K / ρ)
    _ ≤ _ := Real.pow_div_factorial_le_exp (2 * (K / ρ)) (by positivity) N

#print axioms grid_product
#print axioms weight_bound
#print axioms factorial_sum
#print axioms total_weight

/-- Mean data error on a positive length band, with Lebesgue measure. -/
def bandMean (e : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ t in Set.Icc a b, e t) / (b - a)

/-- Lines 708–709. A good point in a subinterval of width ρ, using
the integral over the *whole* band and no continuity of the data. -/
theorem good_sample {a b l ρ : ℝ} {e : ℝ → ℝ}
    (hρ : 0 < ρ) (hal : a ≤ l) (hlb : l + ρ ≤ b)
    (he : IntegrableOn e (Set.Icc a b)) (he0 : ∀ t, 0 ≤ e t) :
    ∃ t ∈ Set.Icc l (l + ρ), e t ≤ (∫ x in Set.Icc a b, e x) / ρ := by
  have hsub : Set.Icc l (l + ρ) ⊆ Set.Icc a b := Set.Icc_subset_Icc hal hlb
  have hμ : volume (Set.Icc l (l + ρ)) ≠ 0 := by
    rw [Real.volume_Icc, add_sub_cancel_left]
    exact (ENNReal.ofReal_pos.mpr hρ).ne'
  have hfin : volume (Set.Icc l (l + ρ)) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  obtain ⟨t, ht, hav⟩ := exists_le_setAverage hμ hfin (he.mono_set hsub)
  have hmono : (∫ x in Set.Icc l (l + ρ), e x) ≤ ∫ x in Set.Icc a b, e x :=
    setIntegral_mono_set he (Filter.Eventually.of_forall he0)
      (Filter.Eventually.of_forall fun _ hx => hsub hx)
  rw [setAverage_eq, Real.volume_real_Icc_of_le (le_add_of_nonneg_right hρ.le),
    add_sub_cancel_left, smul_eq_mul, ← div_eq_inv_mul] at hav
  exact ⟨t, ht, hav.trans (div_le_div_of_nonneg_right hmono hρ.le)⟩

/-- Lines 708–710. Pick from alternating closed intervals. The separation
factor is the full ρ |i−j|, not just ρ. -/
theorem separated_samples {a b ρ : ℝ} {e : ℝ → ℝ} (N : ℕ)
    (hρ : 0 < ρ) (hlen : 2 * ((N : ℝ) + 1) * ρ = b - a)
    (he : IntegrableOn e (Set.Icc a b)) (he0 : ∀ t, 0 ≤ e t) :
    ∃ k : ℕ → ℝ,
      (∀ i ∈ range (N+1), k i ∈ Set.Icc a b ∧
        e (k i) ≤ 2 * ((N : ℝ) + 1) * bandMean e a b) ∧
      ∀ i ∈ range (N+1), ∀ j ∈ range (N+1),
        ρ * (Nat.dist i j : ℝ) ≤ |k i - k j| := by
  let l (i : ℕ) := a + 2 * (i : ℝ) * ρ
  have hleft (i : ℕ) : a ≤ l i :=
    le_add_of_nonneg_right (by positivity)
  have hright (i : ℕ) (hi : i ∈ range (N+1)) : l i + ρ ≤ b := by
    have hi' : (i : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    unfold l
    nlinarith only [hlen, hρ, mul_le_mul_of_nonneg_right hi' hρ.le]
  have hex (i : ℕ) (hi : i ∈ range (N+1)) :=
    good_sample hρ (hleft i) (hright i hi) he he0
  let k (i : ℕ) := if hi : i ∈ range (N+1) then Classical.choose (hex i hi) else 0
  have hk (i : ℕ) (hi : i ∈ range (N+1)) :
      k i ∈ Set.Icc (l i) (l i + ρ) ∧
        e (k i) ≤ (∫ x in Set.Icc a b, e x) / ρ := by
    unfold k
    rw [dif_pos hi]
    exact Classical.choose_spec (hex i hi)
  have hstrict (i j : ℕ) (hi : i ∈ range (N+1)) (hj : j ∈ range (N+1))
      (hij : i < j) : ρ * (Nat.dist i j : ℝ) ≤ k j - k i := by
    have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j from hij)
    have h1 := (hk i hi).1.2
    have h2 := (hk j hj).1.1
    unfold l at h1 h2
    rw [Nat.dist_eq_sub_of_le hij.le, Nat.cast_sub hij.le]
    nlinarith only [h1, h2, mul_le_mul_of_nonneg_right hij' hρ.le]
  refine ⟨k, ?_, ?_⟩
  · intro i hi
    refine ⟨Set.Icc_subset_Icc (hleft i) (hright i hi) (hk i hi).1,
      (hk i hi).2.trans_eq ?_⟩
    unfold bandMean
    rw [← hlen]
    have hn : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    field_simp <;> ring
  · intro i hi j hj
    rcases lt_trichotomy i j with hij | hij | hij
    · rw [abs_sub_comm]
      exact (hstrict i j hi hj hij).trans (le_abs_self _)
    · subst j
      simp
    · rw [Nat.dist_comm]
      exact (hstrict j i hj hi hij).trans (le_abs_self _)

/-- Lines 695–730. Non-asymptotic propagation from an averaged real-band
bound to the point zero. D controls the boundary circle. A and B are
the coefficient of the data and the approximation error on the band.
No assumption about interpolation, specific nodes or values at zero. -/
theorem continuation_from_band
    {a K R ρ A B D : ℝ} {e : ℝ → ℝ} (N : ℕ)
    (ha : 0 < a) (haK : a < K) (hR : K < R)
    (hρ : 0 < ρ) (hlen : 2 * ((N : ℝ) + 1) * ρ = K - a)
    (he : IntegrableOn e (Set.Icc a K)) (he0 : ∀ t, 0 ≤ e t)
    (hA : 0 ≤ A) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hband : ∀ t ∈ Set.Icc a K, ‖F t‖ ≤ A * e t + B)
    (hcircle : ∀ z : ℂ, ‖z‖ = R → ‖F z‖ ≤ D) :
    ‖F 0‖ ≤ Real.exp (2 * (K / ρ)) *
        (A * (2 * ((N : ℝ) + 1) * bandMean e a K) + B)
      + (K / (R - K)) ^ (N+1) * D := by
  obtain ⟨k, hk, hsep⟩ := separated_samples N hρ hlen he he0
  let v : ℕ → ℂ := fun i => k i
  let s := range (N+1)
  have hs : s.Nonempty := ⟨N, self_mem_range_succ N⟩
  have h0 (i : ℕ) (hi : i ∈ s) : 0 ≠ v i := by
    have hki : 0 < k i := ha.trans_le (hk i hi).1.1
    exact (Complex.ofReal_ne_zero.mpr hki.ne').symm
  have hv (i : ℕ) (hi : i ∈ s) : ‖v i‖ ≤ K := by
    have hki : 0 < k i := ha.trans_le (hk i hi).1.1
    simpa only [v, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hki] using (hk i hi).1.2
  have sep (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) :
      ρ * (Nat.dist i j : ℝ) ≤ ‖v i - v j‖ := by
    unfold v
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hsep i hi j hj
  have hinj : Set.InjOn v s := by
    intro i hi j hj hij
    by_contra hne
    have hp : 0 < (Nat.dist i j : ℝ) := by exact_mod_cast Nat.dist_pos_of_ne hne
    have hd := sep i hi j hj
    rw [hij, sub_self, norm_zero] at hd
    exact (mul_pos hρ hp).not_ge hd
  let B₀ := A * (2 * ((N : ℝ) + 1) * bandMean e a K) + B
  have hreal (i : ℕ) (hi : i ∈ s) : ‖F (v i)‖ ≤ B₀ :=
    (hband (k i) (hk i hi).1).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hk i hi).2 hA) le_rfl)
  have hB₀ : 0 ≤ B₀ := (norm_nonneg _).trans (hreal N (self_mem_range_succ N))
  have hK := (ha.trans haK).le
  let S := ∑ i ∈ s, weight s v i * F (v i)
  have hS : ‖S‖ ≤ Real.exp (2 * (K / ρ)) * B₀ := by
    calc
      _ ≤ ∑ i ∈ s, ‖weight s v i * F (v i)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s, ‖weight s v i‖ * B₀ := by
        refine sum_le_sum fun i hi => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hreal i hi) (norm_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (total_weight hK hρ hv sep) hB₀
  have herr : ‖F 0 - S‖ ≤ (K / (R - K)) ^ (N+1) * D := by
    simpa only [S, s, card_range] using
      interpolation_error hs hinj h0 hK hR hv hF hcircle
  have htri := norm_add_le (F 0 - S) S
  rw [sub_add_cancel] at htri
  exact htri.trans ((add_le_add herr hS).trans_eq (add_comm _ _))

#print axioms good_sample
#print axioms separated_samples
#print axioms continuation_from_band
end Interpolation

/-- Line 567. The (real interpolated) cost P_K. -/
def price (K n : ℝ) : ℝ := n * Real.log (Real.exp 1 + n / K)

/-- Lines 673–679. The precise scalar premise used by Corollary 3.1.
Quantification over all natural cutoffs is essential for choosing the
floor only after receiving K and the requested tolerance. -/
def FourierBallBound (X : ℝ → ℝ) (K δE Y C₀ C c : ℝ) : Prop :=
  ∀ N : ℕ, C₀ * K ≤ (N : ℝ) →
    X (c * N) ≤ C * (Real.exp (C * price K N) * δE + Real.exp (-(c * N)) * Y)

section Small

open Helmholtz2D.Radius Helmholtz2D.Cutoff

/-- Lines 735–747. The entire deduction of the small-data corollary,
conditional on Proposition 3.3, monotonicity of the ball norm and the
uniform a priori bound Y ≤ Y₀. The four output constants are chosen
before K, δ, X and the two media. -/
theorem corollary_small {K₀ C₀ C c Y₀ : ℝ}
    (hk₀ : 0 < K₀) (hc₀ : 0 ≤ C₀) (hC : 0 < C)
    (hc : 0 < c) (hy₀ : 0 ≤ Y₀) :
    ∃ B d d' A : ℝ, 1 < B ∧ 0 < d ∧ 0 < d' ∧ 0 < A ∧
      ∀ (K δ δE Y : ℝ) (X : ℝ → ℝ),
      K₀ ≤ K → 0 < δ → δE ≤ δ → Y ≤ Y₀ →
      (∀ r s : ℝ, 0 ≤ r → r ≤ s → X r ≤ X s) →
      FourierBallBound X K δE Y C₀ C c →
      B * K ≤ radius K δ →
      X (2 * d * radius K δ) ≤ A * Real.exp (-(d' * radius K δ)) := by
  let γ := min 1 (1 / (2 * C))
  have hg : 0 < γ := lt_min zero_lt_one (by positivity)
  have hg1 : γ ≤ 1 := min_le_left _ _
  have hcg : C * γ ≤ 1/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp
      (show γ ≤ 1 / (2 * C) from min_le_right _ _)
    linarith
  obtain ⟨B, hB, hcut⟩ := threshold K₀ C₀ γ hk₀ hc₀ hg
  let d := c * γ / 8
  let d' := min (1/4) (c * γ / 4)
  have hd : 0 < d := by unfold d; positivity
  have hd' : 0 < d' := lt_min (by norm_num) (by positivity)
  refine ⟨B, d, d', C * (2 + Y₀), hB, hd, hd', by positivity, ?_⟩
  intro K δ δE Y X hk hδ hδE hY hmon hball hbig
  let L := logBudget δ
  let Q := radius K δ
  have hk' := hk₀.trans_le hk
  have hQ : 0 < Q := hk'.trans_le (radius_ge hk' hδ)
  have hL : 0 ≤ L := zero_le_one.trans (budget_one hδ)
  have hform : Q = K + L / Real.log (Real.exp 1 + L/K) := rfl
  obtain ⟨h2, h4, hC₀, hlarge⟩ := hcut K Q hk hbig
  let N := ⌊γ * (Q-K)⌋₊
  obtain ⟨hn, hlo, _, hp⟩ := chooseN hk' hL hg hg1 Q hform h2 h4 hC₀
  change γ / 4 * Q ≤ (N : ℝ) at hlo
  have hdiff : Q - K ≤ L := by
    have hden := denom_one hk' hL
    have hden' : 0 < denom K L := zero_lt_one.trans_le hden
    have heq : Q - K = L / denom K L := by
      change Q = K + L / denom K L at hform
      linarith only [hform]
    rw [heq, div_le_iff₀ hden']
    exact le_mul_of_one_le_right hL hden
  have hprice : C * price K N ≤ L / 2 := by
    calc
      _ ≤ C * (γ * L) := mul_le_mul_of_nonneg_left hp hC.le
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hcg hL]
  have hdata : Real.exp (C * price K N) * δE ≤ 2 * Real.exp (-(d' * Q)) := by
    have he := exp_error (L := L) hδ rfl (hlarge.trans hdiff) hprice
    have hrate : d' * Q ≤ L / 2 := by
      have hle : d' ≤ 1/4 := min_le_left _ _
      linarith only [mul_le_mul_of_nonneg_right hle hQ.le, h2, hdiff]
    exact (mul_le_mul_of_nonneg_left hδE (Real.exp_pos _).le).trans
      (he.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg hrate)) (by norm_num)))
  have hrad : 2 * d * Q ≤ c * (N : ℝ) := by
    unfold d
    nlinarith only [mul_le_mul_of_nonneg_left hlo hc.le]
  have htail : Real.exp (-(c * (N : ℝ))) * Y ≤ Real.exp (-(d' * Q)) * Y₀ := by
    have hrate : d' * Q ≤ c * (N : ℝ) := by
      have hle : d' ≤ c * γ / 4 := min_le_right _ _
      unfold d at hrad
      linarith only [mul_le_mul_of_nonneg_right hle hQ.le, hrad]
    exact (mul_le_mul_of_nonneg_left hY (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hrate)) hy₀)
  calc
    X (2 * d * Q) ≤ X (c * (N : ℝ)) := hmon _ _ (by positivity) hrad
    _ ≤ _ := hball N hn
    _ ≤ C * (2 * Real.exp (-(d' * Q)) + Real.exp (-(d' * Q)) * Y₀) :=
      mul_le_mul_of_nonneg_left (add_le_add hdata htail) hC.le
    _ = _ := by ring

#print axioms corollary_small
end Small

section HarmonicData

open InnerProductSpace

/-- Lines 681–686, with the Euclidean plane identified with ℂ. -/
def H₁ (ξ x : ℂ) : ℂ := Complex.exp (-Complex.I * (conj ξ * x) / 2)

def H₂ (ξ : ℂ) : ℂ → ℂ :=
  conj (fun x : ℂ => Complex.exp (Complex.I * (conj ξ * x) / 2))

theorem harmonic_pair (ξ : ℂ) :
    HarmonicOnNhd (H₁ ξ) Set.univ ∧ HarmonicOnNhd (H₂ ξ) Set.univ := by
  have hp : Differentiable ℂ (H₁ ξ) := by unfold H₁; fun_prop
  have hm : Differentiable ℂ (fun x : ℂ => Complex.exp (Complex.I * (conj ξ * x) / 2)) := by
    fun_prop
  exact ⟨fun x _ => (hp.analyticAt x).harmonicAt,
    fun x _ => (hm.analyticAt x).harmonicAt_conj⟩

/-- The real part is the real Euclidean dot product. -/
theorem real_phase (ξ x : ℂ) :
    (conj ξ * x).re = ξ.re * x.re + ξ.im * x.im := by
  simp [Complex.mul_re]

/-- Lines 681–691. The product contains neither an additional conjugation
nor any residual growth in the spatial variable. -/
theorem harmonic_product (ξ x : ℂ) :
    H₁ ξ x * H₂ ξ x = Complex.exp (-Complex.I * ((conj ξ * x).re : ℂ)) := by
  change Complex.exp (-Complex.I * (conj ξ * x) / 2) *
    conj (Complex.exp (Complex.I * (conj ξ * x) / 2)) = _
  rw [← Complex.exp_conj, ← Complex.exp_add, Complex.re_eq_add_conj]
  congr 1
  rw [map_div₀, map_mul, Complex.conj_I, show conj (2 : ℂ) = 2 by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]]
  ring

/-- Fourier integral restricted to the support B₁, in the convention of
line 666. The input q is the difference of the two media on that disk. -/
def angularFourier (q : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ x in Metric.ball (0 : ℂ) 1,
    Complex.exp (-Complex.I * ((conj ξ * x).re : ℂ)) * q x

/-- The local representatives only need to agree almost everywhere on
the disk supporting the contrast. Their extensions can be arbitrary. -/
def SameDisk (u v : ℂ → ℂ) : Prop :=
  u =ᵐ[volume.restrict (Metric.ball (0 : ℂ) 1)] v

/-- Lines 687–691. Exact zero-frequency identity, including 2π. -/
theorem zero_frequency (q : ℂ → ℂ) (U V : ℂ → ℂ → ℂ) (ξ : ℂ)
    (hu : SameDisk (U 0) (H₁ ξ)) (hv : SameDisk (V 0) (H₂ ξ)) :
    (∫ x in Metric.ball (0 : ℂ) 1, q x * U 0 x * V 0 x) =
      (2 * Real.pi : ℂ) * angularFourier q ξ := by
  have hπ : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [angularFourier, ← mul_assoc, mul_inv_cancel₀ hπ, one_mul]
  unfold SameDisk at hu hv
  apply integral_congr_ae
  filter_upwards [hu, hv] with x hx hy
  rw [hx, hy, mul_assoc, harmonic_product, mul_comm]

/-- Line 693. Uniform local growth in B₇ for each of the two harmonic
factors. In particular multiplying their individual pointwise sup bounds
costs exactly exp(7 ‖ξ‖). -/
theorem harmonic_growth (ξ x : ℂ) (hx : ‖x‖ ≤ 7) :
    ‖H₁ ξ x‖ ≤ Real.exp (7 * ‖ξ‖ / 2) ∧
    ‖H₂ ξ x‖ ≤ Real.exp (7 * ‖ξ‖ / 2) := by
  have hb (a : ℂ) (ha : ‖a‖ = 1) :
      ‖Complex.exp (a * (conj ξ * x) / 2)‖ ≤ Real.exp (7 * ‖ξ‖ / 2) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div, norm_mul, norm_mul, ha, one_mul, Complex.norm_conj, Complex.norm_two]
    linarith only [mul_le_mul_of_nonneg_left hx (norm_nonneg ξ)]
  refine ⟨hb (-Complex.I) (by simp), ?_⟩
  change ‖conj (Complex.exp (Complex.I * (conj ξ * x) / 2))‖ ≤ _
  rw [Complex.norm_conj]
  exact hb _ Complex.norm_I

#print axioms harmonic_pair
#print axioms real_phase
#print axioms harmonic_product
#print axioms zero_frequency
#print axioms harmonic_growth
end HarmonicData

end Helmholtz.Continuation
end
