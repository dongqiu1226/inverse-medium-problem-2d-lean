import HourEData

/-! Uniform physical constants for the two profiles. Squared norms are
estimated before extracting the half-integer gain in N. -/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Set MeasureTheory Filter Helmholtz.Data
open Helmholtz.Acoustic Helmholtz.ScatteringPhysical
open scoped Real
set_option maxHeartbeats 2300000

def baseMassE := ∫ x : Plane, (profile x)^2

theorem baseMassE_nonneg : 0 ≤ baseMassE := integral_nonneg fun _ => sq_nonneg _

def budgetE (k N j D : ℝ) (f : Plane → ℝ) : Prop :=
  Continuous (transE f) ∧ (∫ x, f x^2) ≤ baseMassE*N^(-2*j) ∧
    energyE k f ≤ D/k*N^(-1-2*j)

variable {k N j D H a m : ℝ} {n : Medium} {f : Plane → ℝ}

theorem oscillatoryE_spatial (N : ℝ) : (∫ x, oscillatory N x^2) ≤ baseMassE := by
  have hf : Continuous (oscillatory N) := profile.continuous.mul (by fun_prop)
  have hs : HasCompactSupport (oscillatory N) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (oscillatory_support N)
  have hi : Integrable (fun x => oscillatory N x^2) :=
    (hf.pow 2).integrable_of_hasCompactSupport (by
      simpa only [pow_two] using! hs.mul_right (f':=oscillatory N))
  have hj : Integrable (fun x : Plane => profile x^2) :=
    (profile.continuous.pow 2).integrable_of_hasCompactSupport (by
      simpa only [pow_two] using! profile.hasCompactSupport.mul_right
        (f':=fun x : Plane => profile x))
  apply integral_mono hi hj
  intro x
  have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one (N*x 0)) 2
  rw [sq_abs,one_pow] at h
  simp only [oscillatory,mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) h

theorem localizedE_spatial (hn : 0 < N) :
    (∫ x, localized N x^2) = baseMassE*(N^2)⁻¹ := by
  unfold localized baseMassE
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x : Plane => profile x^2)
    N (hR:=hn.le),finrank_euclideanSpace_fin,smul_eq_mul,mul_comm]

theorem budgetE_both (h : decayE H) (hn : 1 ≤ N) (hk : N ≤ k)
    (hD : max (oscCostE H) (locCostE H) ≤ D) :
    budgetE k N 0 D (oscillatory N) ∧ budgetE k N 1 D (localized N) := by
  have hp := zero_lt_one.trans_le hn
  have hk' := hp.trans_le hk
  obtain ⟨ho,hl⟩ := max_le_iff.mp hD
  constructor
  · refine ⟨oscillatoryE_cont _,by simpa using oscillatoryE_spatial N,?_⟩
    refine (oscillatoryE_energy h hn hk).trans ((div_le_div_of_nonneg_right ho
      (by positivity : 0 ≤ k*N)).trans_eq ?_)
    rw [mul_zero,sub_zero,Real.rpow_neg_one]
    ring
  · refine ⟨localizedE_cont hp,?_,?_⟩
    · rw [localizedE_spatial hp,mul_one,Real.rpow_neg hp.le,Real.rpow_two]
    · refine (localizedE_energy h hn hk).trans ((div_le_div_of_nonneg_right hl
        (by positivity : 0 ≤ k*N^3)).trans_eq ?_)
      rw [show (-1:ℝ)-2*1 = -((3:ℕ):ℝ) by norm_num,Real.rpow_neg hp.le,Real.rpow_natCast]
      ring

theorem signedE_size (hn : 0 < N) (hs : n.n = signed f N a m) (h : budgetE k N j D f) :
    ‖n.l2‖^2 ≤ baseMassE*a^2*N^(-2*m-2*j) := by
  have he : ‖n.l2‖^2 = (a*N^(-m))^2*(∫ x, f x^2) := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [n.l2_ae] with x hx
    rw [real_inner_self_eq_norm_sq,hx,hs,signed,add_sub_cancel_left,Real.norm_eq_abs,
      sq_abs,mul_pow]
  rw [he]
  refine (mul_le_mul_of_nonneg_left h.2.1 (sq_nonneg _)).trans_eq ?_
  rw [show -2*m-2*j = (-m+-m)+(-2*j) by ring,Real.rpow_add hn,Real.rpow_add hn]
  ring

def incidentCostE (D : ℝ) := Real.sqrt (π*D/2)
def errorCostE (C : ℝ) := Real.sqrt (arcPair.real univ)*C*baseMassE

theorem incidentE_bound (hk : 0 < k) (hn : 0 < N) (hD : 0 ≤ D) (h : budgetE k N j D f)
    (m a : ℝ) :
    ‖incidentE_vector k N m a h.1‖ ≤ incidentCostE D*|a| * (k*N^(-(m+j)-1/2)) := by
  have hc : 0 ≤ incidentCostE D := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [incidentE_energy hk.le]
  refine (mul_le_mul_of_nonneg_left h.2.2 (by positivity)).trans_eq ?_
  have he : (N^(-(m+j)-1/2))^2 = (N^(-m))^2*N^(-1-2*j) := by
    rw [pow_two,pow_two,← Real.rpow_add hn,← Real.rpow_add hn,← Real.rpow_add hn]
    congr 1
    ring
  rw [mul_pow (incidentCostE D*|a|),mul_pow k,he,mul_pow (incidentCostE D),sq_abs,
    incidentCostE,Real.sq_sqrt (by positivity)]
  field_simp <;> ring

theorem coeffE_bound (hk : 0 < k) : ‖coeff k‖*k ≤ k^((5:ℝ)/2) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,coeff_sq hk.le,pow_two (k^((5:ℝ)/2)),← Real.rpow_add hk,
    show (5:ℝ)/2+5/2 = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hp : 1 ≤ 8*π := by linarith [Real.pi_gt_three]
  exact (mul_le_mul_of_nonneg_right (div_le_self (by positivity : 0 ≤ k^3) hp)
    (sq_nonneg k)).trans_eq (by ring)

theorem errorE_bound (hk : 0 < k) (hn : 0 < N) {C : ℝ} (hc : 0 ≤ C)
    (hs : n.n = signed f N a m) (h : budgetE k N j D f) :
    Real.sqrt (arcPair.real univ)*(‖coeff k‖*(C*k*‖n.l2‖^2)) ≤
      errorCostE C*a^2*(k^((5:ℝ)/2)*N^(-2*m-2*j)) := by
  have hm := baseMassE_nonneg
  calc
    _ = Real.sqrt (arcPair.real univ)*C*((‖coeff k‖*k)*‖n.l2‖^2) := by ring
    _ ≤ Real.sqrt (arcPair.real univ)*C*
        (k^((5:ℝ)/2)*(baseMassE*a^2*N^(-2*m-2*j))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (coeffE_bound hk) (signedE_size hn hs h)
        (sq_nonneg _) (by positivity)) (by positivity)
    _ = _ := by unfold errorCostE; ring

end Helmholtz.P1S5Flow.Perturb
end
