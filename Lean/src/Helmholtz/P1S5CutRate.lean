import Helmholtz.P1S5RateSum
import Helmholtz.P1S5PhysicalScale

/-!
Class C. Lemma 5.9, source/main.tex 3118–3127.
Adapt the estimates in OuLocalCutoff and OuCutoffCost to the actual
functions on the unit disk. The cutoff is the one in P1Truncate.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.Concentration Helmholtz.P1Stretch Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff
set_option maxHeartbeats 1300000


def cutTerm (f : Plane → ℝ) (z : Plane) := localCut z * f z

theorem cut_zero {z : Plane} (hz : 1/2 ≤ ‖z‖) : localCut z = 0 :=
  localCut.zero_of_le_dist (by rw [dist_zero_right];exact hz)

abbrev rawDisk := ball (0 : Plane) 1

def localScaled (f : Plane → ℝ) (N : ℕ) (A h s : ℝ) : Prop :=
  ContDiffOn ℝ N f rawDisk ∧ ∀ i ≤ N, ∀ z ∈ rawDisk,
    ‖iteratedFDeriv ℝ i f z‖ ≤ A*h^(s-(i:ℝ))

variable {f : Plane → ℝ} {N : ℕ} {A h s : ℝ} {z : Plane}

theorem cutTerm_support (f : Plane → ℝ) :
    tsupport (cutTerm f) ⊆ closedBall 0 (1/2) := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  by_contra! ht
  exact hz (by simp [cutTerm,cut_zero ht.le])

theorem cutTerm_regular (hf : ContDiffOn ℝ N f rawDisk) :
    ContDiff ℝ N (cutTerm f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ rawDisk
  · exact localCut.contDiff.contDiffAt.mul (hf.contDiffAt (isOpen_ball.mem_nhds hx))
  · have hs : 1/2 < ‖x‖ := by
      simp only [rawDisk,mem_ball,dist_zero_right,not_lt] at hx
      linarith
    have he : cutTerm f =ᶠ[𝓝 x] fun _ ↦ (0:ℝ) := by
      filter_upwards [(continuous_norm.continuousAt (x:=x)).eventually (Ioi_mem_nhds hs)] with z hz
      exact mul_eq_zero_of_left (cut_zero (le_of_lt hz)) _
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem cutTerm_derivative_zero (f : Plane → ℝ) (hz : z ∉ rawDisk) (i : ℕ) :
    iteratedFDeriv ℝ i (cutTerm f) z = 0 := by
  by_contra he
  have hs : z ∈ tsupport (cutTerm f) :=
    support_iteratedFDeriv_subset (𝕜:=ℝ) (f:=cutTerm f) i he
  have hc := cutTerm_support f hs
  rw [mem_closedBall,dist_zero_right] at hc
  exact hz (by rw [rawDisk,mem_ball,dist_zero_right]; linarith)

theorem local_cut_derivative (hf : ContDiffOn ℝ N f rawDisk)
    {j : ℕ} (hj : j ≤ N) (hz : z ∈ rawDisk) :
    ‖iteratedFDeriv ℝ j (cutTerm f) z‖ ≤
    ∑ i ∈ Finset.range (j+1),
      (j.choose i:ℝ) * ‖iteratedFDeriv ℝ i localCut z‖ * ‖iteratedFDeriv ℝ (j-i) f z‖ := by
  have he := norm_iteratedFDerivWithin_mul_le localCut.contDiff.contDiffOn hf
    isOpen_ball.uniqueDiffOn hz (n:=j) (by exact_mod_cast hj)
  have ht : ∀ (g : Plane → ℝ) i,
      iteratedFDerivWithin ℝ i g rawDisk z = iteratedFDeriv ℝ i g z :=
    fun g i ↦ iteratedFDerivWithin_of_isOpen i isOpen_ball hz
  simp only [ht] at he
  exact he

#print axioms cut_zero
#print axioms cutTerm_support
#print axioms cutTerm_regular
#print axioms cutTerm_derivative_zero
#print axioms local_cut_derivative

def derivativeBudget (f : Plane → ℝ) (N : ℕ) (A : ℝ) :=
  ∀ i ≤ N, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ A

theorem compact_derivatives {f : Plane → ℝ} (hf : HasCompactSupport f)
    {N : ℕ} (hd : ContDiff ℝ N f) : ∃ A : ℝ, 0 < A ∧ derivativeBudget f N A := by
  induction N with
  | zero =>
    obtain ⟨B,hB⟩ := hf.exists_bound_of_continuous hd.continuous
    refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
    intro i hi z
    rw [Nat.eq_zero_of_le_zero hi,norm_iteratedFDeriv_zero]
    exact (hB z).trans (le_max_right _ _)
  | succ N ih =>
    obtain ⟨A,hA,hA'⟩ := ih (hd.of_le (by exact_mod_cast Nat.le_succ N))
    obtain ⟨B,hB⟩ := (hf.iteratedFDeriv (𝕜:=ℝ) (N+1)).exists_bound_of_continuous
      (hd.continuous_iteratedFDeriv le_rfl)
    refine ⟨max A B,lt_of_lt_of_le hA (le_max_left _ _),?_⟩
    intro i hi z
    rcases eq_or_lt_of_le hi with rfl | h
    · exact (hB z).trans (le_max_right _ _)
    · exact (hA' i (Nat.le_of_lt_succ h) z).trans (le_max_left _ _)

theorem cutoff_budget (N : ℕ) : ∃ A : ℝ, 0 < A ∧ derivativeBudget localCut N A :=
  compact_derivatives localCut.hasCompactSupport localCut.contDiff

#print axioms compact_derivatives
#print axioms cutoff_budget

def cutCost (N : ℕ) (K A : ℝ) := (2:ℝ)^N*K*A

theorem cutCost_nonneg (N : ℕ) {A K : ℝ} (hk : 0 ≤ K) (ha : 0 ≤ A) :
    0 ≤ cutCost N K A := by unfold cutCost; positivity

theorem binomial_budget {N j : ℕ} (hj : j ≤ N) :
    (∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)) ≤ 2^N := by
  have he : (∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)) = 2^j := by
    exact_mod_cast Nat.sum_range_choose j
  rw [he]
  exact pow_le_pow_right₀ (by norm_num) hj

theorem localScaled.cut {f : Plane → ℝ} {N : ℕ} {K A h s : ℝ}
    (hf : localScaled f N A h s) (hk : derivativeBudget localCut N K)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hh : 0 < h) (hu : h ≤ 1) :
    scaled (cutTerm f) N (cutCost N K A) h s := by
  refine ⟨cutTerm_regular hf.1,fun j hj z ↦ ?_⟩
  have hp := cutCost_nonneg N hK hA
  by_cases hz : z ∈ rawDisk
  · apply (local_cut_derivative hf.1 hj hz).trans
    calc
      _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ) * (K * (A*h^(s-(j:ℝ)))) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have hl := hk i (hi'.trans hj) z
        have hr := (hf.2 (j-i) ((Nat.sub_le j i).trans hj) z hz).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hu (show s-(j:ℝ) ≤ s-((j-i:ℕ):ℝ) by exact sub_le_sub_left (by exact_mod_cast Nat.sub_le j i) s)) hA)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hl hr (norm_nonneg _) hK) (by positivity)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        refine (mul_le_mul_of_nonneg_right (binomial_budget hj)
          (by positivity : 0 ≤ K*(A*h^(s-(j:ℝ))))).trans_eq ?_
        unfold cutCost
        ring
  · rw [cutTerm_derivative_zero f hz,norm_zero]
    positivity

#print axioms cutCost_nonneg
#print axioms binomial_budget
#print axioms localScaled.cut

theorem Rate.cut {f : RealField} (hf : Rate N s f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h ∈ Ioc 0 1, scaled (cutTerm (f h)) N A h s := by
  obtain ⟨K,hK,hk⟩ := cutoff_budget N
  obtain ⟨A,hA,ha⟩ := hf.uniform
  refine ⟨cutCost N K A,cutCost_nonneg _ hK.le hA,?_⟩
  intro h hh
  have ht : localScaled (f h) N A h s := by
    refine ⟨fun z hz => (hf.1 h hh z (mem_ball_zero_iff.mp hz)).contDiffWithinAt,?_⟩
    exact fun j hj z hz => ha h hh j hj z (mem_ball_zero_iff.mp hz)
  exact ht.cut hk hK.le hA hh.1 hh.2

#print axioms Rate.cut
end Helmholtz.P1S5Flow
end
