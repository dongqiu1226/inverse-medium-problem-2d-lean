import HourEPhysical

/-! Identify the incident term and the scattering remainder in the
physical Pattern norm. The two factors 2π have distinct origins:
the angular Fourier normalization and the arclength square. -/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Set MeasureTheory Filter Helmholtz.Data
open Helmholtz.Acoustic Helmholtz.ScatteringPhysical
open Helmholtz.Direct.Cut (Resolvent)
open Helmholtz.Paper.SmoothRows (cutResolvent)
open Helmholtz.HourD (ClassicalFacts physical_volume)
open Helmholtz.P1ChordArea (Pair)
open scoped Real
set_option maxHeartbeats 2100000

variable {H : Helmholtz.Radial.Profile} {S : Set Medium} {n : Medium} {k C N a m : ℝ}
  {f : Plane → ℝ} {F : Forward} {R : Resolvent}

theorem angularE_phase (k t d : ℝ) (x : Plane) :
    incident k (t+π) x * incident k d x =
      Complex.exp (-Complex.I*(inner ℝ x (transferE k (t,d)):ℂ)) := by
  have he (s : ℝ) : direction s = Helmholtz.Concentration.direction s :=
    Helmholtz.HourD.direction_eq s
  rw [incident,incident,← Complex.exp_add,Helmholtz.ScatteringPhysical.antipodal,inner_neg_right,he,he]
  simp only [transferE,real_inner_smul_right,inner_sub_right]
  congr 1
  push_cast
  ring

theorem incidentMomentE_formula (hn : n.n = signed f N a m) (k t d : ℝ) :
    incidentMomentE n k t d =
      ((2*π*(a*N^(-m)):ℝ):ℂ) * transE f (transferE k (t,d)) := by
  have he (x : Plane) : incident k (t+π) x * loadE n k d x =
      ((a*N^(-m):ℝ):ℂ) * (Complex.exp (-Complex.I*(inner ℝ x (transferE k (t,d)):ℂ)) *
      (f x:ℂ)) := by
    rw [loadE,hn,signed,← angularE_phase]
    push_cast
    ring
  unfold incidentMomentE transE Helmholtz.Concentration.hat
  simp_rw [he]
  rw [integral_const_mul,Complex.ofReal_mul (2*π)]
  have hp : ((2*π:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp

def incidentE_pattern (k N m a : ℝ) (f : Plane → ℝ) (x : Pair) : ℂ :=
  coeff k * (((2*π*(a*N^(-m)):ℝ):ℂ) * transE f (transferE k x))

theorem incidentE_mem (k N m a : ℝ) (hf : Continuous (transE f)) :
    MemLp (incidentE_pattern k N m a f) 2 arcPair := by
  have hc : Continuous (incidentE_pattern k N m a f) :=
    continuous_const.mul (continuous_const.mul (hf.comp (transferE_cont k)))
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    (pairE_integrable (hc.norm.pow 2))

def incidentE_vector (k N m a : ℝ) {f : Plane → ℝ} (hf : Continuous (transE f)) : Pattern :=
  (incidentE_mem k N m a hf).toLp _

theorem incidentE_energy (hk : 0 ≤ k) (N m a : ℝ) (hf : Continuous (transE f)) :
    ‖incidentE_vector k N m a hf‖^2 =
    (k^3/(8*π)) * (2*π*(a*N^(-m)))^2 * energyE k f := by
  rw [complexE_energy,energyE,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(incidentE_mem k N m a hf).coeFn_toLp] with x hx
  change ‖incidentE_vector k N m a hf x‖^2 = _
  rw [show incidentE_vector k N m a hf x = incidentE_pattern k N m a f x from hx,
    incidentE_pattern,norm_mul,norm_mul,mul_pow,mul_pow,coeff_sq hk,Complex.norm_real,
    Real.norm_eq_abs,sq_abs] <;> ring

theorem patternE_norm {P : Pattern} {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ᵐ x ∂arcPair, ‖P x‖ ≤ M) :
    ‖P‖ ≤ Real.sqrt (arcPair.real univ)*M := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp P).aestronglyMeasurable).mp (Lp.memLp P)
  have hj : Integrable (fun _ : Pair => M^2) arcPair := pairE_integrable continuous_const
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [complexE_energy,mul_pow,Real.sq_sqrt measureReal_nonneg]
  refine (integral_mono_ae hi hj ?_).trans_eq ?_
  · filter_upwards [h] with x hx
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  · rw [integral_const,smul_eq_mul]

theorem physicalE_remainder (c : ClassicalFacts H) (h : ForwardProblem S F)
    (hn : n ∈ S) (hd : ContDiff ℝ 1 n.n) (hk : 0 < k)
    (hc : 0 ≤ C) (hR : cutResolvent R n.n k 7 7) (hr : ‖R‖ ≤ C/k)
    (hn' : n.n = signed f N a m) (hf : Continuous (transE f)) :
    ‖F n k-incidentE_vector k N m a hf‖ ≤
      Real.sqrt (arcPair.real univ)*(‖coeff k‖*(C*k*‖n.l2‖^2)) := by
  obtain ⟨v,hv,hp⟩ := h n hn k hk
  have hv' := physical_volume c hd hk hv hp
  obtain ⟨P,hP,hp'⟩ := hp
  have he (x : Pair) : P x = coeff k * single k n v x.1 x.2 :=
    congrFun (coefficient_unique (hP x.2) (hv'.far x.2)) x.1
  refine patternE_norm (by positivity) ?_
  filter_upwards [Lp.coeFn_sub (F n k) (incidentE_vector k N m a hf),hp',
    (incidentE_mem k N m a hf).coeFn_toLp] with x hx hy hz
  rw [hx,Pi.sub_apply,← hy,he,
    show incidentE_vector k N m a hf x = incidentE_pattern k N m a f x from hz,
    incidentE_pattern,← incidentMomentE_formula hn' k x.1 x.2,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (singleE_remainder c hd hk hc hR hr hv x.1 x.2)
    (norm_nonneg _)

end Helmholtz.P1S5Flow.Perturb
end
