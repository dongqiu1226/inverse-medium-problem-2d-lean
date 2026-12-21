import NextB2Hermitian
import NextB2Forward

/-! Passing from the physical pairing to positive Fourier mass by
real truncated spectral tests. The lack of global integrability of
each inverse truncation is handled by spatial truncation first. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Kernel (liftR lift_integrable lift_fourier freq_pair fatou_l2)
open Helmholtz.P1S5Polar (Coeffs)
open Helmholtz.Simple.Upper.Incoming.Boundary (PolarInput)
open MeasureTheory Filter FourierTransform Set Metric
open scoped Real Topology ENNReal
set_option maxHeartbeats 2100000

variable {v u : Contrast} {n : ℕ} {A : ℝ}

theorem probe_inner (hv : Integrable (⇑v) volume)
    (he : ⇑(freq u) =ᵐ[volume] probe v n) :
    inner ℝ u v = ‖half u‖^2 := by
  rw [← freq_pair,L2.inner_def,energy]
  apply integral_congr_ae
  filter_upwards [lift_fourier hv,half_ae u,he] with ξ hf hx hu
  rw [hx,divide,hu,hf,probe]
  by_cases h : ξ ∈ closedBall (0:Plane) (n:ℝ)
  · have hw := weightE_pos ξ
    rw [indicator_of_mem h,real_inner_smul_left,real_inner_self_eq_norm_sq,
      smul_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_pow,inv_pow,Real.sq_sqrt hw.le]
    field_simp
  rw [indicator_of_notMem h,inner_zero_left,smul_zero,norm_zero,zero_pow (by decide)]

theorem probe_limit {w : ℕ → Contrast}
    (he : ∀ n, ⇑(freq (w n)) =ᵐ[volume] probe v n) :
    ∀ᵐ ξ ∂volume, Tendsto (fun n => half (w n) ξ) atTop
      (𝓝 (root ξ • 𝓕 (liftR v) ξ)) := by
  filter_upwards [ae_all_iff.mpr he,ae_all_iff.mpr (fun n => half_ae (w n))] with ξ hx hh
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖ξ‖)] with n hn
  have heq : (Real.sqrt (weight ξ))⁻¹*weight ξ = root ξ := by
    change (root ξ)⁻¹*weight ξ = _
    rw [← root_sq ξ,sq,inv_mul_cancel_left₀ (root_pos _).ne']
  rw [hh,divide,hx,probe,indicator_of_mem (show ξ ∈ closedBall (0:Plane) (n:ℝ) by
    simpa using hn.le),smul_smul,heq]

theorem dual_mass (hv : Integrable (⇑v) volume) (ha : 0 ≤ A)
    (h : ∀ w : Contrast, Integrable (⇑w) volume → |inner ℝ w v| ≤ A*‖half w‖) :
    MassE (𝓕 (liftR v)) positiveE A := by
  choose w hw using probe_real hv
  have hb (n : ℕ) : ‖half (w n)‖ ≤ A := by
    have hu := dual_extend h (w n)
    rw [probe_inner hv (hw n),abs_of_nonneg (sq_nonneg _),sq] at hu
    rcases eq_or_lt_of_le (norm_nonneg (half (w n))) with hz|hz
    · exact hz ▸ ha
    exact le_of_mul_le_mul_right hu hz
  have hm := (hat_cont (lift_integrable hv)).measurable
  have hroot : Measurable (fun ξ => root ξ • 𝓕 (liftR v) ξ) :=
    weight_continuous.measurable.sqrt.smul hm
  obtain ⟨hi,hl⟩ := fatou_l2 hroot hb (probe_limit hw)
  have he : (fun ξ => ‖root ξ • 𝓕 (liftR v) ξ‖^2) =
      fun ξ => positiveE ξ * ‖𝓕 (liftR v) ξ‖^2 := by
    funext ξ
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,root_sq,positiveE]
  rw [he] at hi hl
  exact ⟨ha,hm,hi,hl⟩

variable {s : Survey} {a : Medium} {S : Set Medium} {g : Coeffs} {C D B R c : ℝ}

theorem back_meas (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (f : InData s.b) : Measurable (back s a f) :=
  (cut_smooth s).continuous.measurable.mul (angular_meas h f)

theorem back_mem (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (f : InData s.b) : MemLp (back s a f) 2 volume := by
  have hm : MemLp ((ball (0:Plane) s.b).indicator (angularE s a f)) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball).mpr (angular_mem h f)
  refine hm.of_le (back_meas h f).aestronglyMeasurable ?_
  filter_upwards with x
  by_cases hx : x ∈ ball (0:Plane) s.b
  · rw [indicator_of_mem hx,back,norm_mul,Real.norm_of_nonneg (cut_nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (cut_le _ _)
  have ht : s.b ≤ ‖x‖ := by simpa [mem_ball] using hx
  rw [back,cut_zero ((mid_lt s).le.trans (s.hb.le.trans ht)),zero_mul,norm_zero]
  exact norm_nonneg _

theorem back_int (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (f : InData s.b) : Integrable (back s a f) := by
  let u := (back_mem h f).toLp _
  have hu : P1S5Gain.Inside (radiusMid s) u := by
    filter_upwards [(back_mem h f).coeFn_toLp] with x hx
    intro hi
    change ((back_mem h f).toLp _) x = _
    rw [hx,back,cut_zero hi,zero_mul]
  exact hu.integrable.congr (back_mem h f).coeFn_toLp

def backC (s : Survey) (a : Medium) (f : InData s.b) (x : Plane) := (back s a f x:ℂ)

theorem back_mass (hs : s.Valid S) (ha : a ∈ S) (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a)
    (hR : s.D ≤ R) (hc : 0 < c) (hg : g.OnDisk R c B) (he : FullIdentityE s a g)
    (hk : SmoothKernel s g C) (hp : Symbols s a D) (hd : 0 ≤ D)
    (f : InData s.b) :
    MassE (𝓕 (backC s a f)) positiveE (rayCost s C D*‖f‖) := by
  let v := (back_mem h f).toLp _
  have hv : ⇑v =ᵐ[volume] back s a f := (back_mem h f).coeFn_toLp
  have hv' : liftR v =ᵐ[volume] backC s a f := by
    filter_upwards [hv] with x hx
    rw [liftR,hx,backC]
  rw [← funext (Real.fourier_congr_ae hv')]
  apply dual_mass ((back_int h f).congr hv.symm) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  intro w hw
  have he' : inner ℝ w v = ∫ x, w x*back s a f x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [Real.inner_apply,hx,mul_comm]
  rw [he']
  exact back_test hs ha h hR hc hg he hk hp hd _ hw

end Helmholtz.Simple.Upper.HalfOrder
end
