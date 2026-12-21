import HourBCutoffs
import HourDWeak
import CnProbe
import CnShiftedEnergy
import HourDObserved
import WFA2Arc

/-! A free plane-wave test for the outgoing far field. The compact test
is supported strictly inside B₂. Its free residual grows linearly in k,
uniformly in the observation direction, for any prescribed positive floor. -/
noncomputable section
namespace Helmholtz.Main.PlaneTest
open MeasureTheory Filter Set Metric
open scoped Real Topology ContDiff
open Helmholtz.Data (Plane)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Paper.WKB
open Helmholtz.Simple.Upper.Defect (negative_congr local_laplacian)
open Helmholtz.Direct.Acoustic (inc)
open Helmholtz.Direct.Comparison (lap_dx plane_line_deriv incident_smooth laplace_inc inc_unit)
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (projection)
set_option maxHeartbeats 1400000

variable {y : Plane} {k k₀ : ℝ}

def bump : ContDiffBump (0:Plane) := ⟨3/2,7/4,by norm_num,by norm_num⟩

def test (k θ : ℝ) := cutWave bump (inc k θ)

def response (k θ : ℝ) := negativeHelmholtz 1 k (test k θ)

theorem inside (hy : ‖y‖ ≤ 3/2) : bump y = 1 :=
  bump.one_of_mem_closedBall (by rw [mem_closedBall,dist_zero_right]; exact hy)

theorem beyond (k θ : ℝ) (hy : 7/4 < ‖y‖) :
    test k θ =ᶠ[𝓝 y] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
  have h : bump z = 0 := bump.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hz)
  simp [test,cutWave,h]

theorem beyond_response (k θ : ℝ) (hy : 7/4 < ‖y‖) :
    response k θ y = 0 := by
  unfold response
  rw [negative_congr 1 k (beyond k θ hy)]
  simp [negativeHelmholtz,complexLaplace,Concentration.LocalResolvent.lap]

theorem smooth_inc (k θ : ℝ) : ContDiff ℝ ∞ (inc k θ) := by
  unfold inc turn projection
  simp only [← Complex.ofRealCLM_apply]
  fun_prop

theorem test_smooth (k θ : ℝ) : ContDiff ℝ ∞ (test k θ) :=
  (Complex.ofRealCLM.contDiff.comp bump.contDiff).mul (smooth_inc k θ)

theorem test_compact (k θ : ℝ) : HasCompactSupport (test k θ) := by
  have hc : HasCompactSupport (fun z : Plane => (bump z:ℂ)) :=
    bump.hasCompactSupport.comp_left (g := Complex.ofRealCLM) rfl
  exact hc.mul_right

theorem response_continuous (k θ : ℝ) : Continuous (response k θ) := by
  have h : ContDiff ℝ 2 (test k θ) := by simpa using contDiff_infty.mp (test_smooth k θ) 2
  have hl : Continuous (complexLaplace (test k θ)) := continuous_iff_continuousAt.mpr
    fun y => local_laplacian (show LocalC (test k θ) y from
      Eventually.of_forall fun _ => h.contDiffAt)
  change Continuous (fun y => -complexLaplace (test k θ) y - (k:ℂ)^2 * (1:ℂ) * test k θ y)
  exact hl.neg.sub ((continuous_const (y:=(k:ℂ)^2*1)).mul h.continuous)

theorem plane_zero (k θ : ℝ) (y : Plane) : negativeHelmholtz 1 k (inc k θ) y = 0 := by
  have hl := laplace_inc k θ y
  rw [HourD.laplace_dx (incident_smooth k θ),← lap_dx (smooth_inc k θ)] at hl
  rw [negativeHelmholtz,complexLaplace,hl,Pi.one_apply,Complex.ofReal_one]
  ring

theorem plane_slope (hk : 0 < k) (θ : ℝ) (y : Plane) (i : Fin 2) :
    ‖dirOne (inc k θ) y i‖ ≤ k := by
  have hh : LocalC (inc k θ) y :=
    Eventually.of_forall fun _ => (incident_smooth k θ).contDiffAt
  have he := (hh.axis_jet i).2.1.unique (plane_line_deriv y (basisVec i) k θ 0)
  have hs : |projection θ (basisVec i)| ≤ 1 := by
    fin_cases i <;> simp [basisVec,projection,Real.abs_sin_le_one,Real.abs_cos_le_one]
  rw [he,norm_mul,inc_unit,one_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hk]
  exact mul_le_of_le_one_right hk.le hs

theorem bump_cost :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y : Plane, ‖y‖ ≤ 7/4 →
      |laplace bump y| ≤ D ∧ ∀ i, |dirOne bump y i| ≤ D := by
  have hf : ContDiff ℝ 2 bump := bump.contDiff
  have hg : ContDiff ℝ 1 (fderiv ℝ bump) := hf.fderiv_right (by norm_num)
  have hh : Continuous (laplace bump) := continuous_iff_continuousAt.mpr
    fun y => local_laplacian (show LocalC bump y from Eventually.of_forall fun _ => hf.contDiffAt)
  have hk := isCompact_closedBall (0:Plane) (7/4)
  have upper (f : Plane → ℝ) (hc : Continuous f) :
      ∃ A : ℝ, ∀ y ∈ closedBall (0:Plane) (7/4), f y ≤ A := by
    obtain ⟨z,_,hz⟩ := hk.exists_isMaxOn
      ⟨0,Metric.mem_closedBall_self (by norm_num)⟩ hc.continuousOn
    exact ⟨f z,fun _ hy => hz hy⟩
  obtain ⟨C,hC⟩ := upper (fun y => ‖fderiv ℝ bump y‖) hg.continuous.norm
  obtain ⟨D,hD⟩ := upper (fun y => |laplace bump y|) hh.abs
  refine ⟨max 0 (max C D),le_max_left _ _,?_⟩
  intro y hy
  have h : y ∈ closedBall (0:Plane) (7/4) := by rwa [mem_closedBall,dist_zero_right]
  refine ⟨(hD y h).trans ((le_max_right C D).trans (le_max_right _ _)),?_⟩
  intro i
  rw [dirOne,← Real.norm_eq_abs]
  have hb : ‖basisVec i‖ = 1 := by
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
    fin_cases i <;> simp [basisVec]
  refine ((fderiv ℝ bump y).le_opNorm _).trans ?_
  rw [hb,mul_one]
  exact (hC y h).trans ((le_max_left C D).trans (le_max_right _ _))


theorem response_bound (hk₀ : 0 < k₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℝ, k₀ ≤ k → ∀ θ : ℝ, ∀ y, ‖response k θ y‖ ≤ M*k := by
  obtain ⟨D,hD,hd⟩ := bump_cost
  refine ⟨D/k₀+4*D,by positivity,?_⟩
  intro k hk θ y
  have hp := hk₀.trans_le hk
  by_cases hy : ‖y‖ ≤ 7/4
  · have hχ : LocalC bump y := Eventually.of_forall fun _ => bump.contDiff.contDiffAt
    have hv : LocalC (inc k θ) y := Eventually.of_forall fun _ => (incident_smooth k θ).contDiffAt
    obtain ⟨hl,hg⟩ := hd y hy
    rw [response,test,negative_cut 1 k hχ hv,plane_zero,mul_zero,zero_sub,norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,inc_unit,mul_one,norm_mul,
      show ‖(2:ℂ)‖ = 2 by norm_num]
    refine (add_le_add hl
      (mul_le_mul_of_nonneg_left (cross_bound hD hg (plane_slope hp θ y)) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
    have hh := mul_le_mul_of_nonneg_left hk (div_nonneg hD hk₀.le)
    rw [div_mul_cancel₀ _ hk₀.ne'] at hh
    linarith
  rw [beyond_response k θ (lt_of_not_ge hy),norm_zero]
  positivity

#print axioms response_bound
end Helmholtz.Main.PlaneTest
end

/-! The physical radiation coefficient equals the pairing with the free residual.
There is no outgoing high-frequency expansion in this identity. -/
noncomputable section
namespace Helmholtz.Main.PlaneTest
open MeasureTheory Filter Set
open scoped Real Topology ContDiff
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic Helmholtz.Direct.Comparison
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.Optimality.AngularParity (farConstant)
open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk)
open Helmholtz.Concentration.LocalResolvent (lap)
open Helmholtz.Paper.WKB (negativeHelmholtz cutWave)
open Helmholtz.Radial (Profile Nicholson Relations)
set_option maxHeartbeats 1600000

variable {H : Profile} {n : Medium} {u : Field} {k α : ℝ} {A : Slice}

theorem disk_integrable {E : Type*} [NormedAddCommGroup E] {f : Plane → E}
    (hf : Continuous f) : Integrable f (volDisk 2) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:Plane) 2)).mono_set
    Metric.ball_subset_closedBall

theorem plane_moment (hn : OriginalMedium n) (he : ∀ y, 1 ≤ ‖y‖ → n y = 1)
    (hu : OutgoingSolution n k α u) (θ : ℝ) :
    (∫ y, response k θ y * u y ∂volDisk 2) = (k:ℂ)^2 * moment n k u θ := by
  have hw := HourD.classical_forced (n:=n) (k:=k) (F:=0) hu.1.1
    (fun y => by simpa only [Helmholtz.Direct.Comparison.residual,Pi.zero_apply,neg_zero] using hu.1.2 y)
  have ht := (hw _ (test_smooth k θ) (test_compact k θ)).2
  have hi : Integrable (fun y => response k θ y * u y) (volDisk 2) :=
    disk_integrable ((response_continuous k θ).mul hu.1.1.continuous)
  have hj : Integrable (fun y => (k:ℂ)^2*(densitySource n u y*inc k θ y)) unitDisk :=
    (spatial_integrable ((density_cont hn hu.1.1.continuous).mul
      (incident_smooth k θ).continuous)).const_mul _
  have hm : MeasurableSet (ball 2) := Metric.isOpen_ball.measurableSet
  rw [moment,← integral_const_mul,volDisk,unitDisk,← integral_indicator hm,
    ← integral_indicator ball_meas,← sub_eq_zero,
    ← integral_sub (integrable_indicator_iff hm |>.mpr hi)
      (integrable_indicator_iff ball_meas |>.mpr hj)]
  refine Eq.trans (integral_congr_ae ?_) ht
  filter_upwards with y
  simp only [Pi.zero_apply,zero_mul,sub_zero]
  by_cases h : y ∈ ball 2
  · rw [indicator_of_mem h]
    by_cases h₁ : y ∈ ballOne
    · have hnorm : ‖y‖ < 1 := by simpa [ballOne,Metric.mem_ball] using h₁
      rw [indicator_of_mem h₁,response,negativeHelmholtz,Pi.one_apply,Complex.ofReal_one]
      have hv : test k θ y = inc k θ y := by
        simp [test,cutWave,inside (show ‖y‖ ≤ 3/2 by linarith)]
      rw [hv,densitySource]
      change (-lap (test k θ) y - _)*_ - _ = _
      ring
    have hnorm : 1 ≤ ‖y‖ := by simpa [ballOne,Metric.mem_ball] using h₁
    rw [indicator_of_notMem h₁,sub_zero,response,negativeHelmholtz,Pi.one_apply,
      he y hnorm,Complex.ofReal_one,mul_comm]
  have hnorm : 2 ≤ ‖y‖ := le_of_not_gt (mt mem_ball.mpr h)
  have hh : y ∉ ballOne := by
    simp only [ballOne,Metric.mem_ball,dist_zero_right]
    linarith
  rw [indicator_of_notMem h,indicator_of_notMem hh,sub_zero]
  have hy : 7/4 < ‖y‖ := by linarith
  have hz := beyond_response k θ hy
  rw [response,negativeHelmholtz,Pi.one_apply,Complex.ofReal_one,
    (beyond k θ hy).eq_of_nhds] at hz
  change -lap (test k θ) y - (k:ℂ)^2 * 1 * 0 = 0 at hz
  rw [(beyond k θ hy).eq_of_nhds]
  simpa using (congrArg (u y * ·) hz).symm

def prefactor (k : ℝ) := farConstant k / (k:ℂ)^2

theorem prefactor_norm (hk : 0 < k) :
    ‖prefactor k‖ = 1 / (Real.sqrt (8*π)*Real.sqrt k) := by
  rw [prefactor,norm_div,far_constant_norm hk,norm_pow,Complex.norm_of_nonneg hk.le]
  have hp := Real.sqrt_pos.mpr hk
  field_simp
  nlinarith [Real.sq_sqrt hk.le]

theorem plane_far (h : Nicholson H) (d : Relations H) (hl : Lippmann H)
    (hasym : OutgoingHankel H) (hk : 0 < k) (hn : OriginalMedium n)
    (he : ∀ y, 1 ≤ ‖y‖ → n y = 1)
    (hu : OutgoingSolution n k α u) (ha : Pattern k (u-inc k α) A) (θ : ℝ) :
    A (opposite θ) = prefactor k * (∫ y, response k θ y * u y ∂volDisk 2) := by
  rw [far_moment h d hl hasym hk hn hu ha θ,plane_moment hn he hu,prefactor]
  have hz : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

#print axioms plane_far
end Helmholtz.Main.PlaneTest
end

/-! Test a fixed observation angle against an arbitrary L² density of
incident directions. The physical total field is identified at the level of
the Herglotz synthesis, before restricting to the disk. -/
noncomputable section
namespace Helmholtz.Main.PlaneTest
open MeasureTheory Filter Set
open scoped Real Topology ContDiff
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic Helmholtz.Direct.Comparison
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.Radial.Circle (ν CircleL2)
open Helmholtz.HourD
set_option maxHeartbeats 1500000

variable {H : Radial.Profile} {F : Forward} {u v : TotalField}
  {G : Set Medium} {n m : Medium} {k k₀ a C : ℝ} {D : Operators}

theorem response_spatial (k θ : ℝ) : Integrable (response k θ) := by
  have hs : HasCompactSupport (response k θ) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:Plane) 2)
    intro y hy
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at hy
    exact beyond_response k θ (by linarith)
  exact (response_continuous k θ).integrable_of_hasCompactSupport hs

theorem disk_eq (k θ : ℝ) (f : Field) :
    (∫ x, response k θ x * f x ∂volDisk 2) =
      ∫ x, response k θ x * f x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have ht : 2 ≤ ‖y‖ := le_of_not_gt (mt mem_ball.mpr hy)
  rw [beyond_response k θ (show 7/4 < ‖y‖ by linarith),zero_mul]

theorem physical_integral (c : ClassicalFacts H) (hk : 0 < k) (hn : OriginalMedium n)
    (he : ∀ y, 1 ≤ ‖y‖ → n y = 1) (hu : Observes F n k u) (θ α : ℝ) :
    F n k (opposite θ) α = prefactor k * (∫ y, response k θ y * u y α) := by
  rw [← disk_eq k θ (fun y => u y α)]
  exact plane_far c.nicholson c.relations c.lippmann c.hankel hk hn he
    (hu.2 α).1 (hu.2 α).2 θ

theorem test_swap (c : ClassicalFacts H) (hk : 0 < k)
    (hn : OriginalMedium n) (hm : OriginalMedium m)
    (he : ∀ y, 1 ≤ ‖y‖ → n y = 1) (he' : ∀ y, 1 ≤ ‖y‖ → m y = 1)
    (hu : Observes F n k u) (hv : Observes F m k v) (θ : ℝ) (g : CircleL2) :
    averageTurn (fun α => shifted F n m k (θ,α)) g =
      prefactor k * (∫ x, response k θ x * synthesisValue (u-v) g x ∂volDisk 2) := by
  have hc : Continuous (Function.uncurry (u-v)) := hu.1.sub hv.1
  have hs := response_spatial k θ
  have hi (U : TotalField) (hU : Continuous (Function.uncurry U)) (α : ℝ) :
      Integrable (fun y => response k θ y * U y α) := by
    have hh : Continuous (fun y => U y α) := hU.comp (continuous_id.prodMk continuous_const)
    have hp : HasCompactSupport (response k θ) := by
      apply HasCompactSupport.intro (isCompact_closedBall (0:Plane) 2)
      intro y hy
      rw [Metric.mem_closedBall,dist_zero_right,not_le] at hy
      exact beyond_response k θ (by linarith)
    exact ((response_continuous k θ).mul hh).integrable_of_hasCompactSupport hp.mul_right
  rw [disk_eq,multiplier_swap hc (by norm_num : (0:ℝ) ≤ 7/4) hs
    (fun _ hy => beyond_response k θ hy),← averageTurn_mul]
  congr 1
  funext α
  rw [shifted,physical_integral c hk hn he hu,physical_integral c hk hm he' hv,← mul_sub,
    ← integral_sub (hi u hu.1 α) (hi v hv.1 α)]
  simp only [Pi.sub_apply,mul_sub]

theorem physical_cut (c : ClassicalFacts H) (ha : 0 < a)
    (hp : PhysicalCuts D G 2) (hn : n ∈ G) (h : Eligible a n) (hk : 0 < k)
    (horig : OriginalMedium n) (hu : Observes F n k u) (g : CircleL2) :
    ∀ᵐ x ∂volDisk 2, synthesisValue u g x = D.V n k g x := by
  have ht := observed_rows c.nicholson c.relations c.lippmann c.green herglotz hk horig hu
  rw [total_unique c.unique ha h hk ht (hp.total _ hn _ hk) g]
  unfold volDisk
  have hm : MeasurableSet (ball 2) := Metric.isOpen_ball.measurableSet
  filter_upwards [ae_restrict_of_ae (hp.cut n hn k hk g),ae_restrict_mem hm] with x he hx
  rw [he,indicator_of_mem hx]

theorem physical_pair (c : ClassicalFacts H) (ha : 0 < a) (hk : 0 < k)
    (hp : PhysicalCuts D G 2) (hn : n ∈ G) (hm : m ∈ G)
    (en : Eligible a n) (em : Eligible a m)
    (on' : OriginalMedium n) (om : OriginalMedium m)
    (he : ∀ y, 1 ≤ ‖y‖ → n y = 1) (he' : ∀ y, 1 ≤ ‖y‖ → m y = 1)
    (hu : Observes F n k u) (hv : Observes F m k v) (θ : ℝ) (g : CircleL2) :
    averageTurn (fun α => shifted F n m k (θ,α)) g =
      prefactor k * (∫ x, response k θ x * (D.V n k g - D.V m k g) x ∂volDisk 2) := by
  rw [test_swap c hk on' om he he' hu hv]
  congr 1
  apply integral_congr_ae
  filter_upwards [physical_cut c ha hp hn en hk on' hu g,physical_cut c ha hp hm em hk om hv g,
    ae_restrict_of_ae (Lp.coeFn_sub (D.V n k g) (D.V m k g))] with x hx hy hz
  have hc : Continuous (u x) := hu.1.comp (continuous_const.prodMk continuous_id)
  have hd : Continuous (v x) := hv.1.comp (continuous_const.prodMk continuous_id)
  change response k θ x * averageTurn (u x-v x) g = _
  rw [averageTurn_sub hc hd,hz,Pi.sub_apply]
  change response k θ x * (synthesisValue u g x - synthesisValue v g x) = _
  rw [hx,hy]

#print axioms physical_pair
end Helmholtz.Main.PlaneTest
end

/-! Operator control of the cutoff total field implies a uniform bound for
the true angular data over the entire positive half-line above the floor. -/
noncomputable section
namespace Helmholtz.Main.PlaneTest
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic Helmholtz.Direct.Comparison
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.Radial.Circle (ν CircleL2)
open Helmholtz.Paper.SmoothRows (anglesOf angular_pairing angleMass angular_mass row_dual)
open Helmholtz.HourD
set_option maxHeartbeats 1500000

variable {H : Radial.Profile} {F : Forward} {u v : TotalField}
  {G : Set Medium} {n m : Medium} {k k₀ a C M B : ℝ} {D : Operators}

theorem row_mass {f : ℝ → ℂ} (hf : Measurable f)
    (hi : Integrable (fun α => ‖f α‖^2) ν)
    (hB : 0 ≤ B) (test : ∀ g : CircleL2, ‖averageTurn f g‖ ≤ B*‖g‖) :
    (∫ α, ‖f α‖^2 ∂ν) ≤ (2*π*B)^2 := by
  have hc : Measurable (fun α => conj (f α)) := Complex.continuous_conj.measurable.comp hf
  have hr : MemLp (fun α => conj (f α)) 2 ν := by
    rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
    simpa using hi
  let r := hr.toLp _
  have ha : anglesOf (fun _ => f) (fun _ => r) 0 := hr.coeFn_toLp
  have ht : ‖r‖ ≤ 2*π*B := by
    rcases row_dual (r:=r) (M:=B) (fun g => by
      rw [← angular_pairing ha g]
      exact test g) with h|h
    · exact h
    rw [h,norm_zero]
    positivity
  have he := angular_mass ha
  rw [angleMass] at he
  have hn : (2:ℝ)*π ≠ 0 := by positivity
  have hmass := mul_right_cancel₀ hn ((div_eq_div_iff hn hn).mp he)
  exact hmass.trans_le (pow_le_pow_left₀ (norm_nonneg _) ht 2)

def diskSize : ℝ := Real.sqrt (∫ _y, (1:ℝ) ∂volDisk 2)

theorem diskSize_nonneg : 0 ≤ diskSize := Real.sqrt_nonneg _

theorem response_norm (hM : 0 ≤ M) (hk : 0 < k) {θ : ℝ}
    (hb : ∀ y, ‖response k θ y‖ ≤ M*k) (w : Space) :
    ‖∫ y, response k θ y*w y ∂volDisk 2‖ ≤ M*k*diskSize*‖w‖ := by
  have hc := response_continuous k θ
  have hi : Integrable (fun y => ‖response k θ y‖^2) (volDisk 2) :=
    disk_integrable (hc.norm.pow 2)
  have he := (disk_apply hc.measurable hi w).2
  have hq : (∫ y, ‖response k θ y‖^2 ∂volDisk 2) ≤ (M*k*diskSize)^2 := by
    rw [mul_pow,diskSize,Real.sq_sqrt (integral_nonneg (fun _ => zero_le_one)),
      ← integral_const_mul]
    apply integral_mono hi ((integrable_const (1:ℝ)).const_mul _)
    intro y
    rw [mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb y) _
  have hD := diskSize_nonneg
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  exact he.trans (mul_le_mul_of_nonneg_right hq (sq_nonneg _))

def price (M C : ℝ) := M*diskSize*(C+C)/Real.sqrt (8*π)

theorem price_nonneg (hM : 0 ≤ M) (hC : 0 ≤ C) : 0 ≤ price M C := by
  have hD := diskSize_nonneg
  unfold price
  positivity

theorem normalized_pair (hb : BoundedCuts D G 2 k₀ C)
    (hn : n ∈ G) (hm : m ∈ G) (hk₀ : 0 < k₀) (hk : k₀ ≤ k) (hM : 0 ≤ M)
    {θ : ℝ} (hd : ∀ y, ‖response k θ y‖ ≤ M*k) (g : CircleL2) :
    ‖prefactor k * (∫ x, response k θ x * (D.V n k g - D.V m k g) x ∂volDisk 2)‖ ≤
      price M C * ‖g‖ := by
  have hp := hk₀.trans_le hk
  have hD := diskSize_nonneg
  have h (p : Medium) (hp : p ∈ G) :
      ‖D.V p k g‖ ≤ C/Real.sqrt k*‖g‖ :=
    ((D.V p k).le_opNorm g).trans
      (mul_le_mul_of_nonneg_right (hb.synthesis p hp _ hk) (norm_nonneg _))
  have hw := (norm_sub_le _ _).trans (add_le_add (h _ hn) (h _ hm))
  rw [norm_mul,prefactor_norm hp]
  refine (mul_le_mul_of_nonneg_left ((response_norm hM hp hd _).trans
    (mul_le_mul_of_nonneg_left hw (by positivity))) (by positivity)).trans_eq ?_
  unfold price
  have hs := Real.sqrt_pos.mpr hp
  field_simp
  ring_nf
  rw [Real.sq_sqrt hp.le]
  ring

theorem squared_data (c : ClassicalFacts H) (hk₀ : 0 < k₀) (hk : k₀ ≤ k)
    (hn : OriginalMedium n) (hm : OriginalMedium m)
    (hu : Observes F n k u) (hv : Observes F m k v)
    (hB : 0 ≤ B) (h : ∀ θ (g : CircleL2),
      ‖averageTurn (fun α => shifted F n m k (θ,α)) g‖ ≤ B*‖g‖) :
    error F n m k ≤ Real.sqrt (2*π*(2*π*B)^2) := by
  let _ := finite_arc
  have hi := (measured_square c.nicholson c.relations c.exterior WFA2.circle_parseval
    hk₀ hk hn.2.2 hm.2.2 hu hv).1
  obtain ⟨hs,he⟩ := shifted_square hu hv hi
  rw [← he,squareMass]
  apply Real.sqrt_le_sqrt
  rw [integral_prod _ hs]
  calc
    _ ≤ ∫ _θ, (2*π*B)^2 ∂ν := by
      apply integral_mono_ae hs.integral_prod_left (integrable_const _)
      filter_upwards [(integrable_prod_iff hs.aestronglyMeasurable).mp hs |>.1] with θ hθ
      exact row_mass ((shifted_measurable hu hv).comp (measurable_const.prodMk measurable_id))
        hθ hB (h θ)
    _ = _ := by rw [← Helmholtz.Direct.Comparison.arc_mass,← integral_mul_const]; simp

/-- Both the threshold and the constant are chosen before the physical
representative and the two media. There is no compact-frequency patch. -/
theorem uniform_of_cuts (c : ClassicalFacts H) (ha : 0 < a)
    (hp : PhysicalCuts D G 2) (hb : BoundedCuts D G 2 k₀ C) (hk₀ : 0 < k₀)
    {S : Set Data.Medium} (hs : media S ⊆ G)
    (he : ∀ p ∈ S, Eligible a p.n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T ⊆ S, ∀ F : Data.Forward, Acoustic.ForwardProblem T F →
      ∀ p ∈ T, ∀ q ∈ T, ∀ k ≥ k₀, Data.mismatch F p q k ≤ B := by
  obtain ⟨M,hM,hd⟩ := response_bound hk₀
  refine ⟨Real.sqrt (2*π*(2*π*price M C)^2),Real.sqrt_nonneg _,?_⟩
  intro T hT A hA p hp' q hq k hk
  obtain ⟨W,hW,hw⟩ := choose_data hA
  have hn : p.n ∈ media T := ⟨p,hp',rfl⟩
  have hm : q.n ∈ media T := ⟨q,hq,rfl⟩
  have hpos := hk₀.trans_le hk
  obtain ⟨u,hu⟩ := hW _ hn k hpos
  obtain ⟨v,hv⟩ := hW _ hm k hpos
  have op := original (n:=p) (he _ (hT hp')).1
  have oq := original (n:=q) (he _ (hT hq)).1
  have up := physical_observations c.localSource hpos op hu
  have uq := physical_observations c.localSource hpos oq hv
  rw [hw.error hp' hq hpos]
  apply squared_data c hk₀ hk op oq up uq (price_nonneg hM hb.nonneg)
  intro θ g
  rw [physical_pair c ha hpos hp (hs ⟨p,hT hp',rfl⟩) (hs ⟨q,hT hq,rfl⟩) (he _ (hT hp')) (he _ (hT hq)) op oq
    p.exterior q.exterior up uq]
  exact normalized_pair hb (hs ⟨p,hT hp',rfl⟩) (hs ⟨q,hT hq,rfl⟩) hk₀ hk hM (hd k hk θ) g

#print axioms uniform_of_cuts
end Helmholtz.Main.PlaneTest
end
