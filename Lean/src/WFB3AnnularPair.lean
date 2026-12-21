import AnnularModeJets
import WFB3PhysicalPair
import Helmholtz.SimpleExamples

/-!
Lemma 5.8, Theorem 1.2 branch s=m. Build the two actual small
Hölder media first. A separate conditional result takes only the
data estimate on these explicitly prescribed profiles.
-/
noncomputable section
namespace Helmholtz.Concentration.Angular
open Set Filter Metric MeasureTheory Helmholtz.P1S5Flow
open Helmholtz.Data (Medium Forward energyError mismatch)
open Helmholtz.Simple (PolarInput poissonTail)
open scoped Topology ContDiff

theorem real_mode_support (N : ℕ) : tsupport (mode N) ⊆ carrierDisk := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  by_contra! h
  exact hz (mode_zero N (Or.inr h.le))

theorem real_mode_jet (N i : ℕ) (z : Plane) :
    ‖iteratedFDeriv ℝ i (mode N) z‖ ≤ ‖iteratedFDeriv ℝ i (pureMode N) z‖ := by
  change ‖iteratedFDeriv ℝ i (Complex.reCLM ∘ pureMode N) z‖ ≤ _
  rw [Complex.reCLM.iteratedFDeriv_comp_left (smooth_order (pure_smooth N) i).contDiffAt
    (i := i) le_rfl]
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro V
  exact (Complex.abs_re_le_norm _).trans ((iteratedFDeriv ℝ i (pureMode N) z).le_opNorm V)

theorem real_mode_scale (r : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 0 < N → scaled (mode N) r A (N:ℝ)⁻¹ 0 := by
  obtain ⟨A,hA,H⟩ := all_jets r
  have hp := zero_lt_one.trans_le hA
  refine ⟨A*2^r,by positivity,?_⟩
  intro N hN
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  refine ⟨(mode_smooth N).of_le
    (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top),?_⟩
  intro i hi z
  by_cases hz : z ∈ carrierDisk
  · refine (real_mode_jet N i z).trans ((H i hi N z hz).trans ?_)
    rw [zero_sub,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),
      inv_inv,Real.rpow_natCast,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply (pow_le_pow_left₀ (by positivity) (show (N:ℝ)+1 ≤ 2*N by linarith) i).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
  · have he : iteratedFDeriv ℝ i (mode N) z = 0 := by
      by_contra hh
      exact hz (real_mode_support N (support_iteratedFDeriv_subset (𝕜 := ℝ) i hh))
    rw [he,norm_zero]
    positivity

def signedPolar (N : ℕ) (a m : ℝ) (z : Plane) :=
  1 + a * (N:ℝ) ^ (-m) * mode N z

variable {l : ℕ} {β ε m : ℝ}

theorem polar_pairs (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε) :
    let m := (l:ℝ)+β
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 0 < N →
        ∃ u ∈ smallClass l β ε, ∃ v ∈ smallClass l β ε,
          u.n = signedPolar N a m ∧ v.n = signedPolar N (-a) m ∧
          (∃ w : ℂ, ‖w‖ = 1 ∧ ∀ z, u.n (rot w z) = v.n z) ∧
          energyError u v = c*(N:ℝ)^(-m) := by
  let m := (l:ℝ)+β
  obtain ⟨A,hA,H⟩ := real_mode_scale (l+1)
  obtain ⟨E,hE,hE'⟩ := energy_constant
  have hl : 2 ≤ l := by exact_mod_cast (by linarith : (2:ℝ) ≤ l)
  refine ⟨allowedAmplitude l ε A,allowedAmplitude_pos l he hA,?_⟩
  intro a ha ha'
  refine ⟨2*a*Real.sqrt E,by positivity,?_⟩
  intro N hN
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hs : tsupport (mode N) ⊆ closedBall 0 (1/2) :=
    (real_mode_support N).trans (closedBall_subset_closedBall (by norm_num))
  obtain ⟨u,hu,v,hv',hu',hv'',_,he'⟩ := (H N hN).signed_pair hs (by positivity)
    (inv_le_one_of_one_le₀ hn) hA ha ha' hb hv hl
  have hp : ((N:ℝ)⁻¹)^m = (N:ℝ)^(-m) := by
    rw [Real.inv_rpow (by positivity),Real.rpow_neg (by positivity)]
  rw [hp] at hu' hv'' he'
  refine ⟨u,hu,v,hv',hu',hv'',?_,?_⟩
  · obtain ⟨w,hw,hrot⟩ := sign_rotation hN
    refine ⟨w,hw,?_⟩
    intro z
    simp only [hu',hv'',hrot]
    ring
  · rw [hE' N hN] at he'
    have hu0 : 0 ≤ energyError u v := norm_nonneg _
    apply (sq_eq_sq₀ hu0 (by positivity)).mp
    simp only [he',m,mul_pow,Real.sq_sqrt hE.le]
    ring

def PolarData (F : Forward) (l : ℕ) (β ε : ℝ) : Prop :=
  let m := (l:ℝ)+β
  ∃ C a₀ : ℝ, 0 < C ∧ 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
    ∀ N : ℕ, 0 < N → ∀ u ∈ smallClass l β ε, ∀ v ∈ smallClass l β ε,
      u.n = signedPolar N a m → v.n = signedPolar N (-a) m →
      ∀ K : ℝ, 2 ≤ K → ∀ k ∈ Icc 1 K,
        mismatch F u v k ≤ C * ((1+K)^((7:ℝ)/2) * poissonTail (K/4) N)

theorem polar_input {F : Forward} (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β)
    (hv : β ≤ 1) (he : 0 < ε) (hd : PolarData F l β ε) :
    PolarInput (smallClass l β ε) F ((l:ℝ)+β) := by
  obtain ⟨C,b,hC,hb',H⟩ := hd
  obtain ⟨a,ha,hs⟩ := polar_pairs hm hb hv he
  obtain ⟨c,hc,hc'⟩ := hs (min a b) (lt_min ha hb') (min_le_left _ _)
  refine ⟨C,c,hC,hc,?_⟩
  intro N hN
  obtain ⟨u,hu,v,hv',hu',hv'',_,he'⟩ := hc' N hN
  exact ⟨(u,v),⟨hu,hv'⟩,he'.ge,H _ (lt_min ha hb') (min_le_right _ _) N hN u hu v hv' hu' hv''⟩

#print axioms real_mode_support
#print axioms real_mode_jet
#print axioms real_mode_scale
#print axioms polar_pairs
#print axioms polar_input
end Helmholtz.Concentration.Angular
end
