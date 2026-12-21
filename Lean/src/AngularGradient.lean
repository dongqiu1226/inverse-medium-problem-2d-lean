import AngularTail

/-!
Lemma 5.8. Uniform first derivative of the actual annular mode and
admissible amplitudes for the metric perturbations. Classification C.
-/

noncomputable section
namespace Helmholtz.Concentration.Angular
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

/-- An auxiliary smooth extension of the unit angle has norm at most one
and agrees with it on the support of the original cutoff. -/
def shield : ContDiffBump (1/6 : ℝ) := ⟨1/12,1/8,by norm_num,by norm_num⟩

def turn (z : Plane) : ℂ := (shield ‖z‖ : ℂ) * unitCoord z

theorem turn_bound (z : Plane) : ‖turn z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [turn,unitCoord,hz]
  have hh : 0 ≤ shield ‖z‖ := shield.nonneg
  rw [turn,norm_mul,unitCoord_norm hz,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hh]
  exact shield.le_one

theorem turn_smooth : ContDiff ℝ ∞ turn := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    have h : turn =ᶠ[𝓝 (0:Plane)] (fun _ => (0:ℂ)) := by
      filter_upwards [ball_mem_nhds (0:Plane) (by norm_num : (0:ℝ) < 1/24)] with x hx
      rw [mem_ball,dist_zero_right] at hx
      have hs : shield ‖x‖ = 0 := by
        apply shield.zero_of_le_dist
        rw [Real.dist_eq]
        change (1:ℝ)/8 ≤ |‖x‖ - 1/6|
        linarith [neg_le_abs (‖x‖ - 1/6)]
      simp [turn,hs]
    exact contDiffAt_const.congr_of_eventuallyEq h
  have hn : ContDiffAt ℝ ∞ (fun x : Plane => ‖x‖) z := contDiffAt_norm ℝ hz
  have hr : ContDiffAt ℝ ∞ (fun x : Plane => shield ‖x‖) z :=
    shield.contDiff.contDiffAt.comp z hn
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z hr).mul (unitCoord_smooth hz)

theorem pure_succ (N : ℕ) :
    pureMode (N+1) = fun x => pureMode N x * turn x := by
  funext x
  by_cases hout : ‖x‖ ≤ 1/12 ∨ 1/4 ≤ ‖x‖
  · rw [pure_zero _ hout,pure_zero _ hout,zero_mul]
  push Not at hout
  have hh : shield ‖x‖ = 1 := by
    apply shield.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    change |‖x‖-1/6| ≤ 1/12
    exact abs_le.mpr ⟨by linarith [hout.1],by linarith [hout.2]⟩
  simp [pureMode,turn,hh,pow_succ,mul_assoc]

theorem derivative_step (N : ℕ) (z : Plane) :
    ‖fderiv ℝ (pureMode (N+1)) z‖ ≤
      ‖fderiv ℝ (pureMode N) z‖ + ‖fderiv ℝ turn z‖ := by
  have hf := ((pure_smooth N).differentiable (by simp) z).hasFDerivAt
  have ht := (turn_smooth.differentiable (by simp) z).hasFDerivAt
  rw [pure_succ]
  change ‖fderiv ℝ (pureMode N * turn) z‖ ≤ _
  rw [(hf.mul ht).fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,pure_norm]
  have hp : radial z ≤ 1 := cutoff.le_one
  have h₁ := mul_le_of_le_one_left (norm_nonneg (fderiv ℝ turn z)) hp
  have h₂ := mul_le_of_le_one_left (norm_nonneg (fderiv ℝ (pureMode N) z)) (turn_bound z)
  linarith

theorem mode_derivative_le (N : ℕ) (z : Plane) :
    ‖fderiv ℝ (mode N) z‖ ≤ ‖fderiv ℝ (pureMode N) z‖ := by
  have hf := ((pure_smooth N).differentiable (by simp) z).hasFDerivAt
  have hm := Complex.reCLM.hasFDerivAt.comp z hf
  change ‖fderiv ℝ (Complex.reCLM ∘ pureMode N) z‖ ≤ _
  rw [hm.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  exact (Complex.abs_re_le_norm _).trans ((fderiv ℝ (pureMode N) z).le_opNorm v)

theorem derivative_off (N : ℕ) {z : Plane} (hz : 1/4 < ‖z‖) :
    fderiv ℝ (mode N) z = 0 := by
  have h : mode N =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
    filter_upwards [(continuous_norm.tendsto z).eventually (Ioi_mem_nhds hz)] with x hx
    exact mode_zero N (Or.inr (le_of_lt hx))
  rw [h.fderiv_eq (𝕜 := ℝ)]
  simp

/-- The derivative bound is uniform in N. The two fixed compact bounds
are chosen before the induction on angular order. -/
theorem mode_gradient :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ z : Plane, ‖fderiv ℝ (mode N) z‖ ≤ C * (N+1 : ℝ) := by
  have hk : IsCompact carrierDisk := isCompact_closedBall _ _
  have hf := (pure_smooth 0).continuous_fderiv (by simp)
  have ht := turn_smooth.continuous_fderiv (by simp)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn ht.continuousOn
  let C := |B|+|M|+1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro N z
  by_cases hz : z ∈ carrierDisk
  · refine (mode_derivative_le N z).trans ?_
    have h₀ : B ≤ C := by unfold C; linarith [le_abs_self B,abs_nonneg M]
    have h₁ : M ≤ C := by unfold C; linarith [le_abs_self M,abs_nonneg B]
    induction N with
    | zero => simpa using (hB z hz).trans h₀
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith only [ih,derivative_step n z,(hM z hz).trans h₁]
  · simp only [carrierDisk,mem_closedBall,dist_zero_right,not_le] at hz
    rw [derivative_off N hz,norm_zero]
    positivity

def medium (N : ℕ) (a : ℝ) (z : Plane) : ℝ := 1 + a * mode N z

theorem medium_derivative (N : ℕ) (a : ℝ) (z : Plane) :
    fderiv ℝ (medium N a) z = a • fderiv ℝ (mode N) z := by
  have hf := ((mode_smooth N).differentiable (by simp) z).hasFDerivAt
  exact ((hf.const_smul a).const_add 1).fderiv

/-- Inputs for the one-energy escape estimate. The amplitude condition
is imposed simultaneously on both signs. No Hamiltonian estimate is assumed. -/
theorem medium_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ a : ℝ, |a| * (1+C*(N+1:ℝ)) ≤ 1/2 →
      ContDiff ℝ ∞ (medium N a) ∧ (∀ z : Plane, 1/4 ≤ ‖z‖ → medium N a z = 1) ∧
      ∀ z : Plane, 1/2 ≤ medium N a z ∧ medium N a z ≤ 2 ∧
        ‖fderiv ℝ (medium N a) z‖ * ‖z‖ ≤ medium N a z := by
  obtain ⟨C,hC,hgrad⟩ := mode_gradient
  refine ⟨C,hC,?_⟩
  intro N a ha
  refine ⟨contDiff_const.add (contDiff_const.mul (mode_smooth N)),?_,?_⟩
  · intro z hz
    simp [medium,mode_zero N (Or.inr hz)]
  intro z
  have ha₀ : |a| ≤ 1/2 :=
    (le_mul_of_one_le_right (abs_nonneg a) (le_add_of_nonneg_right (by positivity))).trans ha
  have hpert : |a * mode N z| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (mode_bound _ _)).trans ha₀
  have hm : 1/2 ≤ medium N a z := by unfold medium; linarith [(abs_le.mp hpert).1]
  refine ⟨hm,by unfold medium; linarith [(abs_le.mp hpert).2],?_⟩
  rw [medium_derivative]
  by_cases hz : 1/4 < ‖z‖
  · rw [derivative_off N hz,smul_zero,norm_zero,zero_mul]
    linarith
  rw [norm_smul,Real.norm_eq_abs]
  refine le_trans ?_ hm
  calc
    _ ≤ |a| * ‖fderiv ℝ (mode N) z‖ :=
      mul_le_of_le_one_right (by positivity) (by linarith)
    _ ≤ |a| * (1+C*(N+1:ℝ)) := mul_le_mul_of_nonneg_left
      ((hgrad N z).trans (le_add_of_nonneg_left zero_le_one)) (abs_nonneg _)
    _ ≤ _ := ha

theorem medium_pair_energy :
    ∃ E : ℝ, 0 < E ∧ ∀ N : ℕ, 0 < N → ∀ a : ℝ,
      (∫ z : Plane, (medium N a z - medium N (-a) z)^2) = 4 * a^2 * E := by
  obtain ⟨E,hE,he⟩ := energy_constant
  refine ⟨E,hE,?_⟩
  intro N hN a
  calc
    _ = ∫ z : Plane, (4*a^2) * (mode N z)^2 := by
      apply integral_congr_ae
      filter_upwards with z
      unfold medium
      ring
    _ = _ := by rw [integral_const_mul,he N hN]

#print axioms turn_bound
#print axioms turn_smooth
#print axioms pure_succ
#print axioms derivative_step
#print axioms mode_derivative_le
#print axioms derivative_off
#print axioms mode_gradient
#print axioms medium_derivative
#print axioms medium_bounds
#print axioms medium_pair_energy
end Helmholtz.Concentration.Angular
end
