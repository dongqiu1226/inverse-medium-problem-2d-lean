import FinishAAnnularJet

/-! Cut the normalized free point source off before the pole.
The Cartesian Laplacian of this test has a uniformly bounded
O(k) Helmholtz residual, including the region beyond the cutoff.
No regularity of the *total* solution beyond the weak equation
is needed in this step. -/
noncomputable section
namespace Helmholtz.Main.Far
open MeasureTheory Filter Set Metric
open scoped Real Topology ContDiff
open Helmholtz.Data (Plane)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Radial (Profile Relations)
open Helmholtz.Paper.WKB
open Helmholtz.Simple.Upper.Defect
set_option maxHeartbeats 1400000

variable {H : Profile} {x y : Plane} {k : ℝ}

def mask : ContDiffBump (0:Plane) := ⟨3/2,7/4,by norm_num,by norm_num⟩

def test (H : Profile) (k : ℝ) (x : Plane) := cutWave mask (freesource H x k)
def response (H : Profile) (k : ℝ) (x : Plane) := negativeHelmholtz 1 k (test H k x)

theorem inside (hy : ‖y‖ ≤ 3/2) : mask y = 1 :=
  mask.one_of_mem_closedBall (by rw [mem_closedBall,dist_zero_right]; exact hy)

theorem beyond (H : Profile) (k : ℝ) (x : Plane) (hy : 7/4 < ‖y‖) :
    test H k x =ᶠ[𝓝 y] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
  have h : mask z = 0 := mask.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hz)
  simp [test,cutWave,h]

theorem beyond_response (H : Profile) (k : ℝ) (x : Plane) (hy : 7/4 < ‖y‖) :
    response H k x y = 0 := by
  unfold response
  rw [negative_congr 1 k (beyond H k x hy)]
  simp [negativeHelmholtz,complexLaplace,Concentration.LocalResolvent.lap]

theorem test_smooth (d : Relations H) (hk : 0 < k) (hx : 2 ≤ ‖x‖) :
    ContDiff ℝ ∞ (test H k x) := by
  apply contDiff_infty.mpr
  intro j
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases he : y = x
  · subst y
    exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      (beyond H k x (by linarith))
  have hχ : ContDiffAt ℝ j mask y := mask.contDiff.contDiffAt
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y hχ).mul (source_regular d hk he j)

theorem test_compact (H : Profile) (k : ℝ) (x : Plane) :
    HasCompactSupport (test H k x) := by
  have hc : HasCompactSupport (fun z : Plane => (mask z:ℂ)) :=
    mask.hasCompactSupport.comp_left (g := Complex.ofRealCLM) rfl
  exact hc.mul_right

theorem response_continuous (d : Relations H) (hk : 0 < k) (hx : 2 ≤ ‖x‖) :
    Continuous (response H k x) := by
  have h : ContDiff ℝ 2 (test H k x) := by simpa using contDiff_infty.mp (test_smooth d hk hx) 2
  have hl : Continuous (complexLaplace (test H k x)) := continuous_iff_continuousAt.mpr
    fun y => local_laplacian (show LocalC (test H k x) y from
      Eventually.of_forall fun _ => h.contDiffAt)
  have hc := h.continuous
  change Continuous (fun y => -complexLaplace (test H k x) y - (k:ℂ)^2 * (1:ℂ) * test H k x y)
  exact hl.neg.sub ((continuous_const (y:=(k:ℂ)^2*1)).mul hc)

theorem mask_cost :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y : Plane, ‖y‖ ≤ 7/4 →
      |laplace mask y| ≤ D ∧ ∀ i, |dirOne mask y i| ≤ D := by
  have hf : ContDiff ℝ 2 mask := mask.contDiff
  have hg : ContDiff ℝ 1 (fderiv ℝ mask) := hf.fderiv_right (by norm_num)
  have hh : Continuous (laplace mask) := continuous_iff_continuousAt.mpr
    fun y => local_laplacian (show LocalC mask y from Eventually.of_forall fun _ => hf.contDiffAt)
  have hk := isCompact_closedBall (0:Plane) (7/4)
  have upper (f : Plane → ℝ) (hc : Continuous f) :
      ∃ A : ℝ, ∀ y ∈ closedBall (0:Plane) (7/4), f y ≤ A := by
    obtain ⟨z,_,hz⟩ := hk.exists_isMaxOn
      ⟨0,Metric.mem_closedBall_self (by norm_num)⟩ hc.continuousOn
    exact ⟨f z,fun _ hy => hz hy⟩
  obtain ⟨C,hC⟩ := upper (fun y => ‖fderiv ℝ mask y‖) hg.continuous.norm
  obtain ⟨D,hD⟩ := upper (fun y => |laplace mask y|) hh.abs
  refine ⟨max 0 (max C D),le_max_left _ _,?_⟩
  intro y hy
  have h : y ∈ closedBall (0:Plane) (7/4) := by rwa [mem_closedBall,dist_zero_right]
  refine ⟨(hD y h).trans ((le_max_right C _).trans (le_max_right _ _)),?_⟩
  intro i
  rw [dirOne,← Real.norm_eq_abs]
  have hb : ‖basisVec i‖ = 1 := by
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
    fin_cases i <;> simp [basisVec]
  refine ((fderiv ℝ mask y).le_opNorm _).trans ?_
  rw [hb,mul_one]
  exact (hC _ h).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem response_bound (d : Relations H) (ht : TwoOrders H) :
    ∃ M K : ℝ, 0 ≤ M ∧ 1 ≤ K ∧ ∀ k : ℝ, K ≤ k →
      ∀ x : Plane, 2 ≤ ‖x‖ → ∀ y, ‖response H k x y‖ ≤ M*k := by
  obtain ⟨A,K,hA,hK,h⟩ := exterior_jet ht
  obtain ⟨D,hD,hd⟩ := mask_cost
  refine ⟨5*D*A,K,by positivity,hK,?_⟩
  intro k hk x hx y
  have h₀ := zero_lt_one.trans_le (hK.trans hk)
  by_cases hy : ‖y‖ ≤ 7/4
  · have hg : 1/4 ≤ ‖y-x‖ := by
      rw [norm_sub_rev]
      linarith [norm_sub_norm_le x y]
    have hn : y ≠ x := norm_sub_pos_iff.mp (by linarith)
    obtain ⟨hv,hw⟩ := hankel_away d ht k h₀ y x hn
    obtain ⟨hb,hj⟩ := h k hk y x hg
    have hχ : LocalC mask y := Eventually.of_forall fun _ => mask.contDiff.contDiffAt
    obtain ⟨hl,hg'⟩ := hd y hy
    rw [response,test,negative_cut 1 k hχ hv,hw,mul_zero,zero_sub,norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul,
      show ‖(2:ℂ)‖ = 2 by norm_num]
    refine (add_le_add (mul_le_mul hl hb (norm_nonneg _) hD)
      (mul_le_mul_of_nonneg_left (cross_bound hD hg' hj) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (hK.trans hk) (show 0 ≤ D*A by positivity)]
  rw [beyond_response H k x (lt_of_not_ge hy),norm_zero]
  positivity

#print axioms test_smooth
#print axioms response_bound
end Helmholtz.Main.Far
end
