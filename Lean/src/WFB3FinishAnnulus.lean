import WFB3FinishCanonical
import InxActualTail
import InxClosure
import HourAnnular

/-! main.tex, Lemma 5.8. The angular examples are promoted to the
physical carrier, with the same H^s and C¹,¹ budgets as in Section 1.
The measured L² error is in the physical arc length normalization. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Regularization
open Set Filter MeasureTheory
open scoped ContDiff Topology
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.P1S5Flow (smallClass)
open Helmholtz.Nontrapping.PhysicalPrior (vacuum carrier C11 Sobolev)
open Helmholtz.Concentration.Virial (allLaunches escapes)
open Helmholtz.Optimality.AngularParity.Disk (basicGeometry)
open Helmholtz.Optimality.AngularParity.Disk.LogTail
open Helmholtz.Acoustic (ForwardProblem)
set_option maxHeartbeats 2100000

variable {s β ε : ℝ} {l : ℕ} {a b : Medium} {F : Forward}

theorem realizes_raw (f : ForwardProblem differentiableMedia F) :
    ∃ W : Direct.Acoustic.Forward, Direct.Acoustic.Realizes W ∧
      Labels differentiableMedia F W := by
  obtain ⟨W,hW,hw⟩ := choose_data f
  refine ⟨W,?_,hw⟩
  intro n hn k hk θ
  obtain ⟨u,hu⟩ := Smoothing.realize_medium hn.1.continuous hn.2.1 hn.2.2
  have hd : ContDiff ℝ 1 u.n := by rw [hu]; exact hn.1.of_le (by norm_num)
  obtain ⟨V,hV⟩ := hW n ⟨u,hd,hu⟩ k hk
  exact ⟨fun x => V x θ,hV θ⟩

theorem annular_energy (a b : Medium) : energyError a b = Direct.Acoustic.distanceL2 a.n b.n := by
  let v := a.l2-b.l2
  have hn : ‖v‖^2 = ∫ z, ‖v z‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜:=ℝ) v v
  change ‖v‖ = Real.sqrt (∫ z, (a.n z - b.n z)^2)
  rw [← Real.sqrt_sq (norm_nonneg v),hn]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub a.l2 b.l2,a.l2_ae,b.l2_ae] with z hz ha hb
  dsimp only [v]
  rw [hz,Pi.sub_apply,ha,hb,sub_sub_sub_cancel_right,Real.norm_eq_abs,sq_abs]

theorem annular_prior (h : Regular l β ε s a.n) : Sobolev s 1 a := by
  have he : Direct.Comparison.contrast a.n vacuum.n =
      (fun x => (differenceFromOne a.n x:ℂ)) := by
    funext x
    simp [Direct.Comparison.contrast,vacuum,differenceFromOne]
  unfold Sobolev
  rw [prior_transfer,prior_integral,he]
  refine ⟨h.1,?_⟩
  have hh : Real.sqrt (∫ ξ, sobolevDensity s (differenceFromOne a.n) ξ) ≤ 1 := h.2.1
  exact (Real.sqrt_le_iff.mp hh).2

theorem annular_lipschitz (h : Regular l β ε s a.n) : C11 1 a := by
  let u := differenceFromOne a.n
  have hu : a ∈ regular 1 1 1 := h.2.2.1
  obtain ⟨hd,B,D,hD,hc,hB,ht⟩ := h.2.2.1
  have hs : 0 ≤ ∑ j ∈ Finset.range (1+1), B j :=
    Finset.sum_nonneg fun j hj =>
      (norm_nonneg _).trans (hB j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) 0)
  have hle : D ≤ 1 := by linarith
  have hd' (x : Plane) : HasFDerivAt (carrier a)
      (Complex.ofRealCLM.comp (fderiv ℝ u x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hd.differentiable (by norm_num) x).hasFDerivAt
  refine ⟨fun x => ?_,fun x => (hd' x).differentiableAt,?_⟩
  · change ‖((a.n x - 1:ℝ):ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact regular_pointwise hu x
  intro x y
  have hh : ‖iteratedFDeriv ℝ 1 u y - iteratedFDeriv ℝ 1 u x‖ ≤ 1*‖y-x‖ := by
    have hb := ht y x
    rw [Real.rpow_one] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  rw [(hd' y).fderiv,(hd' x).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,← map_sub,Complex.ofRealCLM_apply,Complex.norm_real]
  have hh' := (iteratedFDeriv ℝ 1 u y - iteratedFDeriv ℝ 1 u x).le_opNorm (fun _ => v)
  simp only [ContinuousMultilinearMap.sub_apply,iteratedFDeriv_one_apply,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_one] at hh'
  exact hh'.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

def AnnularPrior (l : ℕ) (β ε s : ℝ) (a : Medium) :=
  ContDiff ℝ ∞ a.n ∧ C11 1 a ∧ Sobolev s 1 a ∧
    allLaunches a.n ∧ escapes a.n ∧
    (s = (l:ℝ)+β → a ∈ smallClass l β ε) ∧ basicGeometry a.n

theorem annular_medium {n : Plane → ℝ} (hg : basicGeometry n) (hr : Regular l β ε s n) :
    ∃ a : Medium, a.n = n ∧ AnnularPrior l β ε s a := by
  obtain ⟨a,rfl⟩ := Smoothing.realize_medium hg.1.continuous
    (fun x => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (hg.2.2 x).1)
    (fun x hx => hg.2.1 x (by linarith))
  exact ⟨a,rfl,hg.1,annular_lipschitz hr,annular_prior hr,
    hr.2.2.2.2.1,hr.2.2.2.2.2,hr.2.2.2.1,hg⟩

#print axioms annular_medium
#print axioms realizes_raw
end Helmholtz.Simple.Diff.Regularization
end
