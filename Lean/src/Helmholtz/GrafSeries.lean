import Mathlib
import Helmholtz.GrafWave
import Helmholtz.BranchAssembly

/-!
# Truncating the Graf series for Lemma 3.2

A mode of positive order j contains the two signed harmonics ±j.
Only order zero occurs once. The hypotheses are the exact addition
formula in the free-field L² space, the single-mode synthesis identities
and bounded angular factors. The finite density, its norm bound, the
tail representation, and its operator bound are constructed below.
-/

noncomputable section
namespace Helmholtz.Continuation
open MeasureTheory Finset Helmholtz.Bessel

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The low Hankel orders are estimated using the same two base orders
and recurrence as for the high-mode Bessel–Hankel product. -/
theorem hankel_low_orders {H : ℝ → ℕ → ℂ} {C K α k y : ℝ} {j N : ℕ}
    (hH : HankelData H k C) (hα : 0 < α) (hK : 0 < K)
    (hk : α*K ≤ k) (hy : 4 ≤ y) (hy' : y ≤ 5) (hj : j ≤ N) :
    ‖H (k*y) j‖ ≤ C * (1 + (N : ℝ)/(2*α*K)) ^ N := by
  have hk' := (mul_pos hα hK).trans_le hk
  have hy₀ : 0 < y := by linarith
  have hC := (norm_nonneg _).trans (hH.zero y hy hy')
  have hratio : 2 * (j : ℝ)/(k*y) ≤ (N : ℝ)/(2*α*K) := by
    have hden : 4 * (α*K) ≤ k*y := by
      linarith only [hk, mul_le_mul_of_nonneg_left hy hk'.le]
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hj' (mul_pos hα hK).le,
      mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg N)]
  have h := hankel_order (H (k*y)) (mul_pos hk' hy₀) (hH.zero y hy hy')
    (hH.one y hy hy') (hH.step y hy hy') j
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hratio) j).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hj)

/-- An L² source controls an integral against a bounded kernel. -/
theorem source_mode_bound (S : Lp ℂ 2 μ) (K : ℂ → ℂ) {d : ℝ}
    (hd : 0 ≤ d) (hK : ∀ᵐ y ∂μ, ‖K y‖ ≤ d) :
    ‖∫ y, K y * S y ∂μ‖ ≤ d * Real.sqrt (μ.real Set.univ) * ‖S‖ := by
  obtain ⟨hi, h⟩ := time_slice_l1 S id continuous_id (fun _ => rfl)
  calc
    _ ≤ ∫ y, d * ‖S y‖ ∂μ := by
      apply norm_integral_le_of_norm_le (hi.norm.const_mul d)
      filter_upwards [hK] with y hy
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left h hd

/-- A uniform pointwise bound is converted to the free-field L² norm. -/
theorem uniform_mode_bound (v : Lp ℂ 2 ν) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ᵐ x ∂ν, ‖v x‖ ≤ d) :
    ‖v‖ ≤ d * Real.sqrt (ν.real Set.univ) := by
  have hν : ν Set.univ ≠ ⊤ := measure_ne_top ν _
  let w := indicatorConstLp 2 MeasurableSet.univ hν d
  have hw : ⇑w =ᵐ[ν] Set.univ.indicator (fun _ : ℂ => d) := indicatorConstLp_coeFn
  calc
    _ ≤ ‖w‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [h, hw] with x hx hwx
      rw [hwx, Set.indicator_of_mem (Set.mem_univ x), Real.norm_eq_abs, abs_of_nonneg hd]
      exact hx
    _ = _ := by
      unfold w
      rw [norm_indicatorConstLp (by norm_num) (by simp), Real.sqrt_eq_rpow,
        Real.norm_eq_abs, abs_of_nonneg hd]
      simp

/-- Orthogonality gives exactly 2N+1 scalar coefficients for the
truncation, including a single monopole. -/
theorem paired_density_bound (a : ℕ → G) (N : ℕ) {d : ℝ}
    (hd : 0 ≤ d) (orth : ∀ i j : ℕ, i ≠ j → inner ℂ (a i) (a j) = 0)
    (hzero : ‖a 0‖^2 ≤ d^2)
    (hpairs : ∀ j : ℕ, j < N → ‖a (j+1)‖^2 ≤ 2*d^2) :
    ‖∑ j ∈ range (N+1), a j‖ ≤ Real.sqrt (2*(N:ℝ)+1)*d := by
  have hs (m : ℕ) (hm : m ≤ N) :
      ‖∑ j ∈ range (m+1), a j‖^2 ≤ (2*(m:ℝ)+1)*d^2 := by
    induction m with
    | zero => simpa using hzero
    | succ m ih =>
      have hsum : inner ℂ (∑ j ∈ range (m+1), a j) (a (m+1)) = 0 := by
        rw [sum_inner]
        exact sum_eq_zero (fun j hj => orth j (m+1) (mem_range.mp hj).ne)
      have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hsum
      rw [sum_range_succ]
      simp only [← pow_two] at hpy
      rw [hpy, Nat.cast_succ]
      linarith only [ih (by omega), hpairs m hm]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact hs N le_rfl

#print axioms hankel_low_orders
#print axioms source_mode_bound
#print axioms uniform_mode_bound
#print axioms paired_density_bound

/-- Fields in the source annulus have measure μ. The free fields on
the small disk have measure ν. The pairing convention absorbs constants,
phases and both signs of j into angular factors bounded by D. -/
structure GrafModes (μ ν : Measure ℂ) (G : Type*) [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] (S : Lp ℂ 2 μ) (v : Lp ℂ 2 ν)
    (I : G →ₗ[ℂ] Lp ℂ 2 ν) (H : ℝ → ℕ → ℂ) (k D : ℝ) where
  ringSupport : ∀ᵐ y ∂μ, 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 5
  diskSupport : ∀ᵐ x ∂ν, ‖x‖ ≤ 9/8
  density : ℕ → G
  mode : ℕ → Lp ℂ 2 ν
  phase : ℕ → Bool → ℂ → ℂ
  angular : ℕ → ℂ → ℂ → ℂ
  orth : ∀ i j, i ≠ j → inner ℂ (density i) (density j) = 0
  hphase : ∀ j sign, ∀ᵐ y ∂μ, ‖phase j sign y‖ ≤ D
  hangular : ∀ j, ∀ᵐ x ∂ν, ∀ᵐ y ∂μ, ‖angular j x y‖ ≤ D
  coefficients : ∀ j,
    let a := fun sign => ∫ y, (phase j sign y * H (k*‖y‖) j) * S y ∂μ
    ‖density j‖^2 = ‖a true‖^2 + (if j = 0 then 0 else ‖a false‖^2)
  modeRep : ∀ j, ∀ᵐ x ∂ν, mode j x =
    ∫ y, (angular j x y * (J j (k*‖x‖) * H (k*‖y‖) j)) * S y ∂μ
  synthesis : ∀ j, I (density j) = mode j
  addition : HasSum mode v

variable {S : Lp ℂ 2 μ} {v : Lp ℂ 2 ν} {I : G →ₗ[ℂ] Lp ℂ 2 ν} {H : ℝ → ℕ → ℂ}
  {α K k C D P : ℝ}

/-- Control every low coefficient using the actual annular integrals.
The normalisation P dominates the two distinct L² volume factors. -/
theorem GrafModes.density_estimate (m : GrafModes μ ν G S v I H k D)
    (N : ℕ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (volumeCost : D * C * Real.sqrt (μ.real Set.univ) ≤ P)
    (hH : HankelData H k C) (hα : 0 < α) (hK : 0 < K) (hk : α*K ≤ k) :
    ‖∑ j ∈ range (N+1), m.density j‖ ≤ P * Real.sqrt (2*(N:ℝ)+1) *
      (1+(N:ℝ)/(2*α*K))^N * ‖S‖ := by
  let B := (1+(N:ℝ)/(2*α*K))^N
  let d := P * B * ‖S‖
  have hP := (by positivity : 0 ≤ D*C*Real.sqrt (μ.real Set.univ)).trans volumeCost
  have hB : 0 ≤ B := by unfold B; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have hcoef (j : ℕ) (hj : j ≤ N) (s : Bool) :
      ‖∫ y, (m.phase j s y * H (k*‖y‖) j) * S y ∂μ‖^2 ≤ d^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    calc
      _ ≤ D * (C*B) * Real.sqrt (μ.real Set.univ) * ‖S‖ := by
        apply source_mode_bound S _ (by positivity)
        filter_upwards [m.hphase j s, m.ringSupport] with y hθ hy
        rw [norm_mul]
        exact mul_le_mul hθ (hankel_low_orders hH hα hK hk hy.1 hy.2 hj)
          (norm_nonneg _) hD
      _ = (D*C*Real.sqrt (μ.real Set.univ)) * B * ‖S‖ := by ring
      _ ≤ d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right volumeCost hB)
        (norm_nonneg _)
  have hzero : ‖m.density 0‖^2 ≤ d^2 := by
    rw [m.coefficients 0]
    simpa only [if_true, add_zero] using hcoef 0 (Nat.zero_le N) true
  have hpair : ∀ j : ℕ, j < N → ‖m.density (j+1)‖^2 ≤ 2*d^2 := by
    intro j hj
    rw [m.coefficients (j+1)]
    simp only [Nat.succ_ne_zero, if_false, two_mul]
    exact add_le_add (hcoef (j+1) hj true) (hcoef (j+1) hj false)
  refine (paired_density_bound m.density N hd m.orth hzero hpair).trans_eq ?_
  unfold d B
  ring

/-- Transfer a bound on the scalar product kernel to its L² mode.
The source and observation masses are kept separate. -/
theorem GrafModes.tail_estimate (m : GrafModes μ ν G S v I H k D)
    (hD : 0 ≤ D)
    (volumeCost : D * Real.sqrt (μ.real Set.univ) * Real.sqrt (ν.real Set.univ) ≤ P)
    (j : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (hK : ∀ x y : ℝ, 0 ≤ x → x ≤ 9/8 → 4 ≤ y → y ≤ 5 →
      ‖J j (k*x) * H (k*y) j‖ ≤ d) :
    ‖m.mode j‖ ≤ P * ‖S‖ * d := by
  calc
    _ ≤ D*d * Real.sqrt (μ.real Set.univ) * ‖S‖ * Real.sqrt (ν.real Set.univ) := by
      apply uniform_mode_bound _ (by positivity)
      filter_upwards [m.modeRep j, m.diskSupport, m.hangular j] with x hrep hx hphase
      rw [hrep]
      apply source_mode_bound S _ (by positivity)
      filter_upwards [m.ringSupport, hphase] with y hy hθ
      rw [norm_mul]
      exact mul_le_mul hθ (hK _ _ (norm_nonneg _) hx hy.1 hy.2) (norm_nonneg _) hD
    _ = (D * Real.sqrt (μ.real Set.univ) * Real.sqrt (ν.real Set.univ)) * ‖S‖ * d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right volumeCost (norm_nonneg _)) hd

/-- The same g controls both the density norm and the approximation.
No truncated-series identity is needed in addition to the full series. -/
theorem GrafModes.truncation (m : GrafModes μ ν G S v I H k D)
    (hD : 0 ≤ D) (hC : 0 ≤ C)
    (cost₁ : D * C * Real.sqrt (μ.real Set.univ) ≤ P)
    (cost₂ : D * Real.sqrt (μ.real Set.univ) * Real.sqrt (ν.real Set.univ) ≤ P)
    (hH : HankelData H k C) (hα : 0 < α) (hK : 0 < K) (hk : α*K ≤ k) (N : ℕ) :
    ∃ (g : G) (tail : ℕ → Lp ℂ 2 ν),
      ‖g‖ ≤ P * Real.sqrt (2 * (N : ℝ) + 1) *
        (1 + (N : ℝ) / (2 * α * K)) ^ N * ‖S‖ ∧
      v - I g = ∑' i, tail i ∧
      ∀ (i : ℕ) (d : ℝ), 0 ≤ d →
        (∀ x y : ℝ, 0 ≤ x → x ≤ 9/8 → 4 ≤ y → y ≤ 5 →
          ‖J ((N+1+i : ℕ) : ℤ) (k*x) * H (k*y) (N+1+i)‖ ≤ d) →
        ‖tail i‖ ≤ P * ‖S‖ * d := by
  refine ⟨∑ j ∈ range (N+1), m.density j, fun i => m.mode (N+1+i),
    m.density_estimate N hD hC cost₁ hH hα hK hk, ?_,
    fun i => m.tail_estimate hD cost₂ (N+1+i)⟩
  have h := m.addition.summable.sum_add_tsum_nat_add (N+1)
  rw [m.addition.tsum_eq] at h
  rw [map_sum]
  simp only [m.synthesis]
  conv_lhs => lhs; rw [← h]
  rw [add_sub_cancel_left]
  apply tsum_congr
  intro i
  rw [Nat.add_comm i (N+1)]

#print axioms GrafModes.density_estimate
#print axioms GrafModes.tail_estimate
#print axioms GrafModes.truncation

/-- Instantiate the angular input of the same-family argument from
annular integrals, the full Graf addition formula and single modes. -/
def GrafModes.angularModel {Z : Type*} [NormedAddCommGroup Z]
    (m : GrafModes μ ν G S v I H k D)
    {ξ : ℂ} {U : Z} {V : G → Z} {A L : ℝ} (T : Lp ℂ 2 ν → Z)
    (hD : 0 ≤ D) (hC : 0 ≤ C)
    (cost₁ : D * C * Real.sqrt (μ.real Set.univ) ≤ P)
    (cost₂ : D * Real.sqrt (μ.real Set.univ) * Real.sqrt (ν.real Set.univ) ≤ P)
    (hH : HankelData H k C) (hα : 0 < α) (hK : 0 < K) (hk : α*K ≤ k)
    (source : ‖S‖ ≤ A * (1+k)^3 * ‖amplitude ξ‖)
    (factor : U = T v) (total : ∀ g, V g = T (I g))
    (elliptic : ∀ g, ‖T v - T (I g)‖ ≤ L * (1+k)^3 * ‖v - I g‖) :
    AngularModel (Lp ℂ 2 ν) G Z ξ U V α K k A P C L where
  s := ‖S‖
  v := v
  T := T
  I := I
  H := H
  hH := hH
  source := by simpa only [norm_norm] using source
  factor := factor
  total := total
  elliptic := elliptic
  truncation := by
    intro N _ _
    simpa only [norm_norm] using m.truncation hD hC cost₁ cost₂ hH hα hK hk N

end Helmholtz.Continuation
end
