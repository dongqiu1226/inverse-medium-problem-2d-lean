import HourEOptical
import HourBCuts

/-! The parametrix is only needed for k ≥ k₀. For the bounded interval
1 ≤ k ≤ max(1,k₀), estimate the exact acoustic far field using the
same family of volume resolvents as in the reverse transfer. -/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Set MeasureTheory Filter Helmholtz.Data
open Helmholtz.Acoustic Helmholtz.ScatteringPhysical
open Helmholtz.Direct.Cut (Resolvent)
open Helmholtz.Direct.Comparison (InUnit)
open Helmholtz.Paper.SmoothRows (cutResolvent)
open Helmholtz.HourD (ClassicalFacts physical_volume)
open Helmholtz.Optimality.AngularParity.Disk.Wide (MaterialBound unitDisk CutAt)
open scoped Real
set_option maxHeartbeats 2000000

variable {H : Helmholtz.Radial.Profile} {S : Set Medium} {F : Forward} {n : Medium}
  {k K M C : ℝ} {R : Resolvent}

theorem contrastE_energy (hn : MaterialBound M n.n) :
    ‖n.l2‖^2 ≤ unitDisk.real univ*M^2 := by
  have hmem := (memLp_two_iff_integrable_sq_norm (Lp.memLp n.l2).aestronglyMeasurable).mp
    (Lp.memLp n.l2)
  have he : (∫ x, ‖n.l2 x‖^2) = ∫ x, ‖n.n x-1‖^2 := by
    refine integral_congr_ae ?_
    filter_upwards [n.l2_ae] with x hx
    rw [hx]
  have hi : Integrable (fun x => ‖n.n x-1‖^2) := by
    refine hmem.congr ?_
    filter_upwards [n.l2_ae] with x hx
    rw [hx]
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  rw [he]
  have he' : (∫ x, ‖n.n x-1‖^2) = ∫ x, ‖n.n x-1‖^2 ∂unitDisk := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [hn.2.2 x hx]
  rw [he']
  refine (integral_mono (show Integrable (fun x => ‖n.n x-1‖^2) unitDisk from hi.integrableOn)
    (integrable_const (M^2)) ?_).trans_eq ?_
  · intro x
    exact pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hn.2.1 x) 2
  · rw [integral_const,smul_eq_mul]

theorem incidentE_volume (hn : MaterialBound M n.n) (k t d : ℝ) :
    ‖incidentMomentE n k t d‖ ≤ unitDisk.real univ*M := by
  have hunit : InUnit (fun x => incident k (t+π) x * loadE n k d x) :=
    fun x hx => by dsimp only; rw [loadE_unit n k d x hx,mul_zero]
  rw [incidentMomentE,hunit.integral]
  refine (norm_integral_le_of_norm_le (integrable_const M) ?_).trans_eq ?_
  · filter_upwards with x
    rw [norm_mul,incidentE_abs,one_mul,loadE,norm_mul,incidentE_abs,mul_one,
      ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hn.2.1 x
  · rw [integral_const,smul_eq_mul]

def capE (M C K : ℝ) :=
  Real.sqrt (arcPair.real univ) *
    (Real.sqrt (K^3/(8*π)) * (C*K*(unitDisk.real univ*M^2) + unitDisk.real univ*M))

theorem capE_nn (hm : 0 ≤ M) (hc : 0 ≤ C) (hK : 0 ≤ K) : 0 ≤ capE M C K := by
  unfold capE
  positivity

theorem lowE_data (c : ClassicalFacts H) (h : ForwardProblem S F)
    (hm : 0 ≤ M) (hc : 0 ≤ C) (hk : 0 < k) (hK : k ≤ K)
    (hs : n ∈ S) (hn : MaterialBound M n.n) (hd : ContDiff ℝ 1 n.n)
    (hr : CutAt H n k C R) :
    ‖F n k‖ ≤ capE M C K := by
  have hK' := hk.trans_le hK
  have hcoeff : ‖coeff k‖ ≤ Real.sqrt (K^3/(8*π)) := by
    apply Real.le_sqrt_of_sq_le
    rw [coeff_sq hk.le]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hk.le hK 3) (by positivity)
  obtain ⟨v,hv,hp⟩ := h n hs k hk
  have hw := physical_volume c hd hk hv hp
  obtain ⟨P,hP,hp'⟩ := hp
  unfold capE
  refine patternE_norm (by positivity) ?_
  filter_upwards [hp'] with z hz
  have he : P z = coeff k * single k n v z.1 z.2 :=
    congrFun (coefficient_unique (hP z.2) (hw.far z.2)) z.1
  rw [← hz,he,norm_mul]
  refine mul_le_mul hcoeff ?_ (norm_nonneg _) (Real.sqrt_nonneg _)
  have h₁ := (singleE_remainder c hd hk hc hr.cut hr.norm hv z.1 z.2).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hK hc) (contrastE_energy (n:=n) hn)
      (sq_nonneg _) (by positivity))
  have h₂ := incidentE_volume (n:=n) hn k z.1 z.2
  exact (norm_le_norm_sub_add _ (incidentMomentE n k z.1 z.2)).trans (add_le_add h₁ h₂)

theorem lowE_pair (c : ClassicalFacts H) (h : ForwardProblem S F)
    (hm : 0 ≤ M) (hc : 0 ≤ C) (hk : 0 < k) (hK : k ≤ K)
    {u w : Medium} {T : Resolvent} (hu : u ∈ S) (hw : w ∈ S)
    (hu' : MaterialBound M u.n) (hw' : MaterialBound M w.n)
    (hd : ContDiff ℝ 1 u.n) (hd' : ContDiff ℝ 1 w.n)
    (hr : CutAt H u k C R) (ht : CutAt H w k C T) :
    mismatch F u w k ≤ (2*capE M C K*K)*k⁻¹ := by
  have hK' := hk.trans_le hK
  have h₁ := lowE_data c h hm hc hk hK hu hu' hd hr
  have h₂ := lowE_data c h hm hc hk hK hw hw' hd' ht
  refine ((norm_sub_le _ _).trans (add_le_add h₁ h₂)).trans ?_
  rw [← two_mul,← div_eq_mul_inv,le_div_iff₀ hk]
  exact mul_le_mul_of_nonneg_left hK (mul_nonneg (by norm_num) (capE_nn hm hc hK'.le))

end Helmholtz.P1S5Flow.Perturb
end
