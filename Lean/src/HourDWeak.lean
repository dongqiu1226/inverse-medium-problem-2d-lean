import HourDConvention
import CnTestRellich

/-!
Fixed-frequency classical-to-distributional bridge. Only the test field
has compact support. The field under consideration is merely C² and
need not belong to L² on the full plane.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
open Helmholtz.Radial Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Direct.Comparison Helmholtz.WaveWindow.Control
open Helmholtz.Concentration (basisVec)
open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Paper.SmoothRows (rawForced)
open Helmholtz.WaveWindow.FirstWave.PlanarTests (line_deriv integral_direction_zero dir)
open Helmholtz.Optimality.AngularParity.Disk (axis)
namespace Helmholtz.HourD

variable {n : Medium} {k : ℝ} {u φ F : Field}

theorem dx_compact (i : Fin 2) (hs : HasCompactSupport φ) : HasCompactSupport (dx i φ) := by
  apply HasCompactSupport.intro (show IsCompact (tsupport φ) from hs)
  intro x hx
  by_contra hh
  exact hx (tsupport_fderiv_apply_subset ℝ (basisVec i) (subset_tsupport _ hh))

theorem dx_one (i : Fin 2) (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (dx i u) :=
  (show ContDiff ℝ 1 (fderiv ℝ u) from hu.fderiv_right (by norm_num)).clm_apply contDiff_const

theorem dx_twice_cont (i : Fin 2) (hu : ContDiff ℝ 2 u) : Continuous (dx i (dx i u)) :=
  ((dx_one i hu).continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem transfer_test (i : Fin 2) (hu : ContDiff ℝ 2 u)
    (ht : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    zeroTest (differenceTerm i φ u) := by
  have hc : Continuous (concomitant i φ u) :=
    ((dx_smooth i ht).continuous.mul hu.continuous).sub
      (ht.continuous.mul (dx_one i hu).continuous)
  have hd : Continuous (differenceTerm i φ u) :=
    ((dx_smooth i (dx_smooth i ht)).continuous.mul hu.continuous).sub
      (ht.continuous.mul (dx_twice_cont i hu))
  have hi := hc.integrable_of_hasCompactSupport (μ := volume)
    (show HasCompactSupport (dx i φ*u - φ*dx i u) from
      (dx_compact i hs).mul_right.sub hs.mul_right)
  have hj := hd.integrable_of_hasCompactSupport (μ := volume)
    (show HasCompactSupport (dx i (dx i φ)*u - φ*dx i (dx i u)) from
      (dx_compact i (dx_compact i hs)).mul_right.sub hs.mul_right)
  refine ⟨hj,integral_direction_zero (basisVec i) hi hd hj ?_⟩
  intro x t
  have ha := line_deriv (ht.differentiable (by simp)) x (basisVec i) t
  have hb := line_deriv (hu.differentiable (by norm_num)) x (basisVec i) t
  have hg := line_deriv ((dx_smooth i ht).differentiable (by simp)) x (basisVec i) t
  have hh := line_deriv ((dx_one i hu).differentiable one_ne_zero) x (basisVec i) t
  convert! (hg.mul hb).sub (ha.mul hh) using 1 <;>
    simp only [concomitant,differenceTerm,dir,dx] <;> ring

theorem laplace_dx (hu : ContDiff ℝ 2 u) (x : Plane) :
    laplace u x = dx 0 (dx 0 u) x + dx 1 (dx 1 u) x := by
  rw [laplace,line_second hu,line_second hu]
  unfold dx
  simp [basisVec]

theorem classical_forced (hu : ContDiff ℝ 2 u) (h : ∀ x, residual n k u x = -F x) :
    rawForced k n u F := by
  intro φ ht hs
  have ht' := ((transfer_test 0 hu ht hs).add (transfer_test 1 hu ht hs)).scale (-1)
  apply ht'.change
  filter_upwards with x
  have he : F x = -(dx 0 (dx 0 u) x + dx 1 (dx 1 u) x + (k:ℂ)^2 * n x * u x) := by
    have h' := h x
    rw [Helmholtz.Direct.Comparison.residual,laplace_dx hu] at h'
    rw [h',neg_neg]
  rw [he,Pi.add_apply,lap_dx ht]
  unfold differenceTerm
  ring

theorem sommerfeld_radiates (hu : ContDiff ℝ 2 u) (hs : Sommerfeld k u) :
    radiates (1/k) u := by
  refine ⟨Eventually.of_forall (hu.differentiable (by norm_num)),?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR,hr⟩ := hs ε hε
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop R)]
    with x hx
  have hp := hR.trans_le hx
  have he := polar_identity hp
  have ht : HasDerivAt (fun t : ℝ => t • axis (bearing x)) (axis (bearing x)) ‖x‖ := by
    simpa only [one_smul] using (hasDerivAt_id' ‖x‖).smul_const (axis (bearing x))
  have ha : ‖x‖⁻¹ • x = axis (bearing x) := by
    calc
      _ = ‖x‖⁻¹ • (‖x‖ • axis (bearing x)) := congrArg (‖x‖⁻¹ • ·) he.symm
      _ = _ := inv_smul_smul₀ hp.ne' _
  have hh := hr ‖x‖ hx (bearing x)
  have hd := ((hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt ‖x‖ ht).deriv
  simp only [Function.comp_def] at hd
  rw [hd,he] at hh
  rw [dist_zero_right,radial,ha,Complex.ofReal_div,Complex.ofReal_one,one_div,div_inv_eq_mul]
  exact hh

theorem lippmann_from_free {H : Profile} (hg : FreeGreen H) (hd : HomogeneousUnique) :
    Lippmann H := by
  intro m hm t ht α w hw
  have hs := defect_unit hm t w
  have hc := defect_continuous hm.1.continuous t hw.1.1.continuous
  obtain ⟨hv,hv',hr⟩ := hg t ht _ (hs.square hc) hs.compact
  have h₂ := hw.1.1.sub (incident_smooth t α)
  have he : rawForced t 1 (w-inc t α) (defect m t w) := by
    apply classical_forced (u := w-inc t α) h₂
    intro x
    rw [Helmholtz.Direct.Comparison.residual,laplace_sub hw.1.1 (incident_smooth t α),laplace_inc,
      Pi.one_apply,Complex.ofReal_one,Pi.sub_apply,defect]
    linear_combination hw.1.2 x
  apply sub_eq_zero.mp
  exact hd 1 contDiff_const (fun _ => zero_lt_one) (fun _ _ => rfl) _ ht _
    (h₂.continuous.sub hv) (homogeneous_difference he hv' (ae_of_all _ (fun _ => rfl)))
    ((sommerfeld_radiates h₂ hw.2).sub hr)

#print axioms classical_forced
#print axioms sommerfeld_radiates
#print axioms lippmann_from_free
end Helmholtz.HourD
end
