import Helmholtz.P1S5Disk
import Helmholtz.P1S5Pair
import Helmholtz.P1S5Riesz

/-!
Class C. Lemma 5.5, source/main.tex 1640–1678.
Polarize the Riesz identity on every finite disk, including the
larger disk used for testing. The physical kernel is uncut on the
pair of supports.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel Helmholtz.P1S5Riesz Helmholtz.P1RayFourier
open Set MeasureTheory Filter Metric FourierTransform
set_option maxHeartbeats 1200000

def cap (r : ℝ) := (closedBall (0:Plane) (2*r)).indicator (fun z => ‖z‖⁻¹)

def direct (v w : Contrast) (p : Plane × Plane) := v p.1*w p.2*‖p.1-p.2‖⁻¹

theorem cap_same (r : ℝ) (z : Plane) (hz : ‖z‖ ≤ 2*r) : cap r z = ‖z‖⁻¹ :=
  indicator_of_mem (by simpa [mem_closedBall] using hz : z ∈ closedBall (0:Plane) (2*r)) _

theorem cap_bound (r : ℝ) : Bound (cap r) (fun x y => cap r (x-y)) := by
  have hm : Measurable (cap r) :=
    continuous_norm.measurable.inv.indicator measurableSet_closedBall
  have hp (z : Plane) : 0 ≤ cap r z := indicator_nonneg (fun _ _ => by positivity) _
  refine ⟨hp,?_,?_,hm.comp (measurable_fst.sub measurable_snd),fun _ _ _ =>
    (abs_of_nonneg (hp _)).le⟩
  · intro x y
    simp only [cap,indicator,mem_closedBall,dist_zero_right,norm_sub_rev x y]
  have h : LocallyIntegrable (fun x : Plane => ‖x‖⁻¹) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
      (by simp [Plane]) (by simp [Plane]) ?_ continuous_norm.measurable.inv.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity),one_mul,Real.rpow_neg_one]
  exact (integrable_indicator_iff measurableSet_closedBall).mpr
    (h.integrableOn_isCompact (isCompact_closedBall _ _))

variable {r : ℝ} {v w : Contrast} {U V : State}

theorem direct_int (hv : Inside r v) (hw : Inside r w) :
    Integrable (direct v w) (volume.prod volume) := by
  apply ((cap_bound r).mixed_int v w).congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hv,
    Measure.quasiMeasurePreserving_snd.ae hw] with p hx hy
  rcases le_or_gt r ‖p.1‖ with h|h
  · simp [mixed,direct,hx h]
  rcases le_or_gt r ‖p.2‖ with h'|h'
  · simp [mixed,direct,hy h']
  rw [mixed,direct,cap_same _ _ (by linarith [norm_sub_le p.1 p.2])]
  ring

theorem direct_self (hv : Inside r v) (hu : Spectral v U) :
    (∫ p, direct v v p ∂(volume.prod volume)) = ‖U‖^2 := by
  have hm := (Lp.stronglyMeasurable v).measurable
  have hp := scale_average ((hm.comp measurable_fst).mul (hm.comp measurable_snd))
    (measurable_fst.sub measurable_snd) off_diag (direct_int hv hv)
  have he : riesz v =ᵐ[volume] (fun ξ => ‖realHat v ξ‖^2 * ‖ξ‖⁻¹) := by
    filter_upwards [lift_fourier hv.integrable] with ξ hξ
    rw [riesz,hξ,div_eq_mul_inv]
    rfl
  have hs := scale_average (z := id) ((hat_cont hv.integrable).norm.pow 2).measurable
    measurable_id (off_point 0) (hv.riesz_int.congr he)
  simp only [Pi.pow_apply,id_eq] at hs
  rw [hu.energy_eq,integral_congr_ae he,hs]
  let F := fun s => ∫ ξ, ‖realHat v ξ‖^2 * P1S5Riesz.kernel s ξ
  exact hp.trans ((integral_congr_ae (Eventually.of_forall (gaussian_pair hv.integrable))).trans
    (integral_neg_eq_self F volume))

theorem direct_pair (hv : Inside r v) (hw : Inside r w)
    (hu : Spectral v U) (hh : Spectral w V) :
    (∫ p, direct v w p ∂(volume.prod volume)) = inner ℝ U V := by
  have h := direct_self (hv.sub hw) (hu.sub hh)
  have he : direct (v-w) (v-w) =ᵐ[volume.prod volume]
      (direct v v + direct w w) - (direct v w + direct v w ∘ Prod.swap) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_sub v w),
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_sub v w)] with p hx hy
    simp only [Pi.sub_apply,Pi.add_apply,direct,Function.comp_apply,Prod.fst_swap,Prod.snd_swap,
      hx,hy,norm_sub_rev p.2 p.1]
    ring
  have hi := direct_int hv hw
  have h₁ := direct_int hv hv
  have h₂ := direct_int hw hw
  have h₃ : Integrable (direct v w ∘ Prod.swap) (volume.prod volume) := hi.swap
  have ht : (∫ p, direct (v-w) (v-w) p ∂(volume.prod volume)) =
      (∫ p, direct v v p ∂(volume.prod volume)) + (∫ p, direct w w p ∂(volume.prod volume)) -
      ((∫ p, direct v w p ∂(volume.prod volume)) + (∫ p, direct v w p ∂(volume.prod volume))) := by
    rw [integral_congr_ae he,integral_sub' (h₁.add h₂) (hi.add h₃),integral_add' h₁ h₂,integral_add' hi h₃]
    simp only [Function.comp_apply,integral_prod_swap]
  rw [ht,direct_self hv hu,direct_self hw hh,norm_sub_sq_real] at h
  linarith

#print axioms cap_same
#print axioms cap_bound
#print axioms direct_int
#print axioms direct_self
#print axioms direct_pair
end Helmholtz.P1S5Gain
end
