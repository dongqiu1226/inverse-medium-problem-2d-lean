import HourDBand

/-! Lines 493–505, with the physical k² Green kernel. The scattered
field and the far-field representative are those selected by the forward
problem. The two arguments can use different classical representatives
of the same measured pattern. -/
noncomputable section
open Set MeasureTheory
open scoped Real
open Helmholtz.Data Helmholtz.Acoustic Helmholtz.ScatteringPhysical
open Helmholtz.Direct.Comparison
open Helmholtz.Optimality.AngularParity (turn farConstant)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk)
open Helmholtz.Continuation.Original.Sobolev (volumeCylinder freeCylinder)
namespace Helmholtz.HourD
local notation "Pt" => Helmholtz.Data.Plane
variable {H : Radial.Profile} {n m : Medium} {k : ℝ} {v w : ℝ → Pt → ℂ}

theorem far_constant (hk : 0 < k) : farConstant k = coeff k := by
  have he : (Real.sqrt k : ℂ)^2 = (k:ℂ) := by exact_mod_cast Real.sq_sqrt hk.le
  have hs : (Real.sqrt k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk).ne'
  have hp : (Real.sqrt (8*π) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [farConstant,coeff,turn,Real.sqrt_mul (by positivity),Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_mul]
  field_simp
  <;> rw [he]
  <;> ring

theorem single_eq (n : Medium) (v : ℝ → Pt → ℂ) (k t d : ℝ) :
    single k n v (opposite t) d = moment n.n k (field k v d) t := by
  have he (x : Pt) : incident k (opposite t + π) x = Direct.Acoustic.inc k t x := by
    rw [incident,antipodal,inner_neg_right,projection_eq,opposite_projection,neg_neg,
      Direct.Acoustic.inc,turn,Complex.ofReal_mul]
    congr 1
    ring
  unfold single moment
  apply integral_congr_ae
  filter_upwards with x
  rw [he,mul_comm]
  rfl

def kernel (H : Radial.Profile) (k : ℝ) := volumeCylinder (fun t j => H j t) k

theorem kernel_symmetric (H : Radial.Profile) (k : ℝ) (x y : Pt) :
    kernel H k x y = kernel H k y x := by
  unfold kernel volumeCylinder freeCylinder
  rw [norm_sub_rev]

theorem kernel_eq (H : Radial.Profile) (k : ℝ) (x y : Pt) :
    kernel H k x y = freqKernel H k (x,y) := by
  unfold kernel volumeCylinder freeCylinder freqKernel freeKernel
  simp only [Continuation.outgoingFactor,norm_sub_rev y x]

theorem kernel_integrable (c : ClassicalFacts H) (hk : 0 < k) :
    Integrable (Function.uncurry (kernel H k))
      (ScatteringPhysical.diskMeasure.prod ScatteringPhysical.diskMeasure) := by
  have he : Function.uncurry (kernel H k) = freqKernel H k := funext fun p => kernel_eq H k p.1 p.2
  rw [he]
  refine ((integrable_const (μ := unitDisk.prod unitDisk) (1:ℝ)).add
    (kernelEnvelope_integrable H k)).mono' (freqKernel_meas c.relations hk).aestronglyMeasurable ?_
  filter_upwards with p
  have hb := freqKernel_bound c.nicholson hk le_rfl p
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖freqKernel H k p‖-1)]

theorem scattered_integral (c : ClassicalFacts H) (hn : ContDiff ℝ 1 n.n)
    (hk : 0 < k) (hs : ∀ θ, solution n k θ (v θ)) (d : ℝ) (x : Pt) :
    v d x = ∫ y, kernel H k x y * source k n v d y ∂ScatteringPhysical.diskMeasure := by
  have hw : Direct.Acoustic.OutgoingSolution n.n k d (field k v d) := solution_eq (hs d)
  have hv := c.lippmann n.n (original hn) k hk d _ hw
  rw [total_sub] at hv
  calc
    _ = freeField H k (defect n.n k (field k v d)) x := congrFun hv x
    _ = ∫ y, kernel H k x y * source k n v d y := by
      apply integral_congr_ae
      filter_upwards with y
      rw [kernel_eq,freqKernel,defect,source]
      ring
    _ = _ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have ht : 1 ≤ ‖y‖ := by simpa [Metric.mem_ball] using hy
      simp [source,n.exterior y ht]

theorem physical_volume (c : ClassicalFacts H) (hn : ContDiff ℝ 1 n.n)
    (hk : 0 < k) (hs : ∀ θ, solution n k θ (v θ)) {P : Pattern}
    (hp : represents k v P) : VolumeSolution k n v (kernel H k) := by
  refine ⟨hs,fun d => ae_of_all _ (scattered_integral c hn hk hs d),?_⟩
  obtain ⟨p,he,_⟩ := hp
  intro d
  have hw : Direct.Acoustic.OutgoingSolution n.n k d (field k v d) := solution_eq (hs d)
  have ha := expansion_eq.mp (he d)
  have ha' : Direct.Acoustic.Pattern k (field k v d - Direct.Acoustic.inc k d)
      (fun t => p (t,d)) := by rw [total_sub]; exact ha
  have h (t : ℝ) : p (t,d) = coeff k * single k n v t d := by
    obtain ⟨θ,rfl⟩ := reverse_parameter t
    rw [single_eq,← far_constant hk]
    exact far_moment c.nicholson c.relations c.lippmann c.hankel hk (original hn) hw ha' θ
  simp_rw [← h]
  exact he d

theorem physical_difference (c : ClassicalFacts H) (hn : ContDiff ℝ 1 n.n)
    (hm : ContDiff ℝ 1 m.n) (hk : 0 < k) (hv : ∀ θ, solution n k θ (v θ))
    (hw : ∀ θ, solution m k θ (w θ)) {P Q : Pattern}
    (hp : represents k v P) (hq : represents k w Q) (d : ℝ) :
    expansion k (v d - w d)
      (fun t => coeff k * productKernel k v w (Nontrapping.mediumDifference n m) (t,d)) :=
  difference_from_volume (kernel_symmetric H k) (physical_volume c hn hk hv hp)
    (physical_volume c hm hk hw hq)
    (kernel_finite_of_raw_integral (kernel_integrable c hk) hv hw) d

#print axioms physical_volume
#print axioms physical_difference
end Helmholtz.HourD
end
