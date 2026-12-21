import ShellDirections

/-!
Cutoff profile of Lemma 4.8. Arbitrary positive real orders are
recovered from integer-order directional estimates. Neither the
number of directions nor any of the constants depend on h.
-/
noncomputable section
namespace Helmholtz.Nontrapping.EscapeGraph

open Set MeasureTheory Metric
open scoped ContDiff

theorem test_directions :
    ∃ s : Finset Plane, ∀ z : Plane, z ≠ 0 →
      ∃ v ∈ s, ‖z‖ ≤ ‖phaseRate z v‖ := by
  classical
  let U : Plane → Set Plane := fun v => {u | (1:ℝ)/2 < inner ℝ u v}
  have ho (v : Plane) : IsOpen (U v) :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hcov : sphere (0:Plane) 1 ⊆ ⋃ v, U v := by
    intro x hx
    have hx' : ‖x‖ = 1 := by simpa using mem_sphere.mp hx
    refine mem_iUnion.mpr ⟨x,?_⟩
    change (1:ℝ)/2 < inner ℝ x x
    rw [real_inner_self_eq_norm_sq,hx']
    norm_num
  obtain ⟨s,hs⟩ := (isCompact_sphere (0:Plane) 1).elim_finite_subcover U ho hcov
  refine ⟨s,?_⟩
  intro z hz
  have hpos := norm_pos_iff.mpr hz
  have hu : ‖z‖⁻¹ • z ∈ sphere (0:Plane) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne']
  obtain ⟨v,hv⟩ := mem_iUnion.mp (hs hu)
  obtain ⟨hvs,hv'⟩ := mem_iUnion.mp hv
  change (1:ℝ)/2 < inner ℝ (‖z‖⁻¹ • z) v at hv'
  rw [real_inner_smul_left,← div_eq_inv_mul,
    lt_div_iff₀ hpos] at hv'
  refine ⟨v,hvs,?_⟩
  unfold phaseRate
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  have h : 0 < inner ℝ z v := by linarith
  nlinarith only [hv',mul_nonneg (sub_nonneg.mpr
    (show (1:ℝ) ≤ Real.pi by linarith [Real.pi_gt_three])) h.le]

theorem inverse_moment (n : ℕ) {m : Plane → ℂ} (hm : ContDiff ℝ ∞ m)
    (hk : HasCompactSupport m) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, ‖z‖^n * ‖inverseIntegral m z‖ ≤ C := by
  classical
  induction n generalizing m with
  | zero =>
    let B := ∫ ξ, ‖m ξ‖
    have hb : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
    refine ⟨B+1,by positivity,?_⟩
    intro z
    rw [pow_zero,one_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [norm_mul,phase_norm,one_mul]
    exact le_add_of_nonneg_right zero_le_one
  | succ n ih =>
    obtain ⟨s,hs⟩ := test_directions
    choose C hc hb using fun v => ih (direction_smooth hm v) (direction_compact hk v)
    have hsum : 0 ≤ ∑ v ∈ s, C v := Finset.sum_nonneg fun v _ => (hc v).le
    refine ⟨(∑ v ∈ s, C v)+1,by positivity,?_⟩
    intro z
    by_cases hz : z = 0
    · simp only [hz,norm_zero,zero_pow (Nat.succ_ne_zero n),zero_mul]; positivity
    obtain ⟨v,hv,hproj⟩ := hs z hz
    calc
      _ = ‖z‖^n * (‖z‖ * ‖inverseIntegral m z‖) := by rw [pow_succ,mul_assoc]
      _ ≤ ‖z‖^n * (‖phaseRate z v‖ * ‖inverseIntegral m z‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hproj (norm_nonneg _))
          (by positivity)
      _ = ‖z‖^n * ‖inverseIntegral (directional v m) z‖ := by
        rw [inverse_direction hm hk,norm_mul,norm_neg]
      _ ≤ C v := hb v z
      _ ≤ _ := (Finset.single_le_sum (f := C) (fun i _ => (hc i).le) hv).trans
        (le_add_of_nonneg_right zero_le_one)


theorem moment_decay {g : Plane → ℂ}
    (hmom : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ z, ‖z‖^n * ‖g z‖ ≤ C)
    (P : ℝ) (hp : 0 < P) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, ‖z‖^P * ‖g z‖ ≤ C * radialTail ‖z‖ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (P+3)
  obtain ⟨A,ha,h₀⟩ := hmom 0
  obtain ⟨B,hb,h₁⟩ := hmom n
  refine ⟨8*(A+B),by positivity,?_⟩
  intro z
  unfold radialTail
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  rcases le_total ‖z‖ 1 with h | h
  · have hpow := Real.rpow_le_rpow (norm_nonneg z) h hp.le
    rw [Real.one_rpow] at hpow
    have hnorm := h₀ z
    rw [pow_zero,one_mul] at hnorm
    have hs : (1+‖z‖)^3 ≤ (2:ℝ)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
    exact (mul_le_mul (mul_le_mul hpow hnorm (norm_nonneg _) zero_le_one) hs
      (by positivity) (by positivity)).trans (by linarith only [hb])
  · have hpos := zero_lt_one.trans_le h
    have hpow := Real.rpow_le_rpow_of_exponent_le h hn.le
    rw [Real.rpow_natCast,Real.rpow_add hpos,Real.rpow_ofNat] at hpow
    have hs : (1+‖z‖)^3 ≤ (2*‖z‖)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ ‖z‖^P * ‖g z‖ * (2*‖z‖)^3 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 8 * ((‖z‖^P*‖z‖^3)*‖g z‖) := by ring
      _ ≤ 8 * (‖z‖^n*‖g z‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left ((h₁ z).trans (le_add_of_nonneg_left ha.le))
        (by norm_num)

theorem profile_from_symbol {Φ : Frame} (hinv : InverseL1 Φ)
    (dilate : PlaneDilation) {m : Plane → ℂ} (hm : ContDiff ℝ ∞ m)
    (hk : HasCompactSupport m) {D : ℝ → L2Op} (hd : Acts Φ D m) :
    KernelProfile D := by
  let n := fun ξ => m (scaled 1 ξ)
  have hs : ContDiff ℝ ∞ (scaled 1) := by unfold scaled; fun_prop
  have hn : ContDiff ℝ ∞ n := hm.comp hs
  have hc : HasCompactSupport n := scaled_compact hk zero_lt_one
  exact ⟨planeProfile m,inverse_continuous hn.continuous hc,
    fun h hh => scaled_representation hinv dilate hm.continuous hk hd hh,
    moment_decay (fun j => inverse_moment j hn hc)⟩

/-- Direct replacement for the profile input of physical_shell. -/
theorem physical_profiles (hinv : InverseL1 physicalFrame)
    (dilate : PlaneDilation) (φ : Plane → ℂ) :
    ∀ ψ : Plane → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ tsupport φ → ∀ D : ℝ → L2Op, Acts physicalFrame D ψ → KernelProfile D :=
  fun _ hs hk _ _ hD => profile_from_symbol hinv dilate hs hk hD

#print axioms test_directions
#print axioms inverse_moment
#print axioms moment_decay
#print axioms profile_from_symbol
#print axioms physical_profiles

end Helmholtz.Nontrapping.EscapeGraph
end
