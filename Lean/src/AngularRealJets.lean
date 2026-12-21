import AnnularModeJets
import ProfileJets

/- The modes in the medium are real. Differentiate the actual function
a * Re(pureMode N) before estimating the multilinear operator norm. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Angular
open Lines

def wave (N : ℕ) (a : ℝ) (z : Plane) := a * mode N z

theorem wave_smooth (N : ℕ) (a : ℝ) : ContDiff ℝ ∞ (wave N a) :=
  contDiff_const.mul (mode_smooth N)

theorem wave_tuple (N : ℕ) (a : ℝ) (i : ℕ) (z : Plane) (u : Fin i → Plane) :
    iteratedFDeriv ℝ i (wave N a) z u = a * (iteratedFDeriv ℝ i (pureMode N) z u).re := by
  induction i generalizing z with
  | zero => simp only [iteratedFDeriv_zero_apply,wave,mode]
  | succ i ih =>
    let v := Fin.tail u
    let F := fun x => iteratedFDeriv ℝ i (pureMode N) x v
    let G := fun x => iteratedFDeriv ℝ i (wave N a) x v
    have he : G = fun x => a * (F x).re := funext fun x => ih x v
    have hv : (Fin.cons (u 0) v : Fin (i+1) → Plane) = u := by
      funext j
      exact Fin.cases rfl (fun k => by rw [Fin.cons_succ]; rfl) j
    have hf := smooth_order (pure_smooth N) (i+1)
    have hF : DifferentiableAt ℝ F z := by
      have hd : Differentiable ℝ (iteratedFDeriv ℝ i (pureMode N)) :=
        hf.differentiable_iteratedFDeriv (m := i) (by exact_mod_cast Nat.lt_succ_self i)
      exact ((atTuple v).hasFDerivAt.comp z (hd z).hasFDerivAt).differentiableAt
    have hG : ContDiff ℝ (i+1:ℕ) (wave N a) :=
      (wave_smooth N a).of_le
        (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)
    have h₀ := (real_tuple_diff hG v z).2 (u 0)
    have h₁ := derivative_fixed_tuple hf v z (u 0)
    rw [hv] at h₀ h₁
    have hd := ((Complex.reCLM.hasFDerivAt.comp z hF.hasFDerivAt).const_mul a).fderiv
    change fderiv ℝ G z (u 0) = _ at h₀
    change fderiv ℝ F z (u 0) = _ at h₁
    rw [← h₀,← h₁,he]
    exact DFunLike.congr_fun hd (u 0)

theorem wave_projection (N : ℕ) (a : ℝ) (i : ℕ) (z : Plane) :
    ‖iteratedFDeriv ℝ i (wave N a) z‖ ≤ |a| * ‖iteratedFDeriv ℝ i (pureMode N) z‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro u
  rw [wave_tuple,Real.norm_eq_abs,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    ((iteratedFDeriv ℝ i (pureMode N) z).le_opNorm u)) (abs_nonneg a)

theorem wave_supported (N : ℕ) (a : ℝ) : tsupport (wave N a) ⊆ carrierDisk := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  change z ∈ closedBall (0:Plane) (1/4)
  rw [mem_closedBall,dist_zero_right]
  by_contra! h
  exact hz (by simp only [wave,mode_zero N (Or.inr h.le),mul_zero])

theorem wave_jets (r : ℕ) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ N : ℕ, ∀ a : ℝ, ∀ i : ℕ, i ≤ r → ∀ z : Plane,
      ‖iteratedFDeriv ℝ i (wave N a) z‖ ≤ |a| * A*(N+1:ℝ)^i := by
  obtain ⟨A,ha,h⟩ := all_jets r
  have hp := zero_lt_one.trans_le ha
  refine ⟨A,ha,?_⟩
  intro N a i hi z
  by_cases hz : z ∈ carrierDisk
  · rw [mul_assoc]
    exact (wave_projection N a i z).trans
      (mul_le_mul_of_nonneg_left (h i hi N z hz) (abs_nonneg _))
  have hzero : z ∉ tsupport (wave N a) := fun h' => hz (wave_supported N a h')
  rw [zero_derivative_off_support hzero,norm_zero]
  positivity

theorem wave_scaled_jets (r : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 1 ≤ N → ∀ m b : ℝ, ∀ i : ℕ, i ≤ r → ∀ z : Plane,
      ‖iteratedFDeriv ℝ i (wave N (b/(N:ℝ)^m)) z‖ ≤
        |b| * A * (N:ℝ)^((i:ℝ)-m) := by
  obtain ⟨A,ha,h⟩ := wave_jets r
  have hp := zero_lt_one.trans_le ha
  refine ⟨A*2^r,by positivity,?_⟩
  intro N hN m b i hi z
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn' := zero_lt_one.trans_le hn
  have hw : (N+1:ℝ)^i ≤ 2^r * (N:ℝ)^i := by
    apply (pow_le_pow_left₀ (by positivity) (show (N+1:ℝ) ≤ 2*N by linarith) i).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
  apply (h N _ i hi z).trans
  apply (mul_le_mul_of_nonneg_left hw (by positivity)).trans
  rw [abs_div,abs_of_pos (Real.rpow_pos_of_pos hn' m),Real.rpow_sub hn',Real.rpow_natCast]
  exact le_of_eq (by ring)

#print axioms wave_smooth
#print axioms wave_tuple
#print axioms wave_projection
#print axioms wave_supported
#print axioms wave_jets
#print axioms wave_scaled_jets
end Helmholtz.Concentration.Angular
end
