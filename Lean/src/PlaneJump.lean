import KernelJump
import DiskBessel

/-!
# Actual plane-wave correlation in the Hankel jump

Class C, Lemma 6.3, normalization and first variation. The incident
waves are defined on the entire Euclidean plane. The support radius
used to derive the Bessel formula is removed by rescaling before the
correlation is evaluated. The radius of a perturbation plays no role.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate
namespace Helmholtz.Instability.FirstBorn.Kernels
open Helmholtz.Concentration Helmholtz.Optimality.AngularParity
open Helmholtz.Optimality.AngularParity.Disk
open Helmholtz.Simple.CircularData

theorem bessel_conj (n : ℕ) (t : ℝ) : conj (bessel n t) = bessel n t := by
  have ht := (bessel_sum n t).of_norm.hasSum
  have hc : Continuous (fun z : ℂ => conj z) := by fun_prop
  have hs : Tendsto (fun s : Finset ℕ => conj (∑ j ∈ s, besselTerm n j t))
      atTop (𝓝 (conj (bessel n t))) := hc.continuousAt.tendsto.comp ht
  have hterm (j : ℕ) : conj (besselTerm n j t) = besselTerm n j t := by
    simp [besselTerm,map_ofNat]
  simp only [map_sum,hterm] at hs
  exact tendsto_nhds_unique hs ht

theorem bessel_real (n : ℕ) (t : ℝ) : ((bessel n t).re:ℂ) = bessel n t := by
  have he := congrArg Complex.im (bessel_conj n t)
  simp only [Complex.conj_im] at he
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im]
    linarith

theorem zeroth_incidence {k : ℝ} (hk : 0 ≤ k) (p : ℂ) :
    incident k p 0 = (2*(π:ℂ)) * bessel 0 (k*‖p‖) := by
  let c := 4*(1+‖p‖)
  have hc : 0 < c := by unfold c; positivity
  let q := ((c⁻¹:ℝ):ℂ) * p
  have hn : ‖q‖ = ‖p‖ / c := by
    unfold q
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    ring
  have hq : ‖q‖ ≤ 1/4 := by
    rw [hn,div_le_iff₀ hc]
    unfold c
    linarith
  have he : Helmholtz.Optimality.AngularParity.oscillation k p 0 = Helmholtz.Optimality.AngularParity.oscillation (k*c) q 0 := by
    funext t
    rw [Helmholtz.Optimality.AngularParity.oscillation,Helmholtz.Optimality.AngularParity.oscillation,ray,ray]
    have hr : (q * turn t).re = (p * turn t).re / c := by
      unfold q
      rw [mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
      ring
    rw [hr]
    congr 1
    field_simp <;> ring
  have hf : incident k p 0 = incident (k*c) q 0 := by rw [incident,he,incident]
  have h₀ : scalarGrouped (k*c) q 0 = bessel 0 (k*‖p‖) := by
    have hm : k*c*‖q‖ = k*‖p‖ := by rw [hn]; field_simp <;> ring
    simpa only [Nat.cast_zero,pow_zero,one_mul,hm] using scalar_positive (k*c) q 0
  rw [hf,scalar_projection (mul_nonneg hk hc.le) hq,h₀,periodC,periodR]
  push_cast
  <;> rfl

def incidentPlane (k : ℝ) (z : Plane) (t : ℝ) := turn (k*projection t z)

def radialReal (k : ℝ) (z x : Plane) : ℝ := (bessel 0 (k*‖z-x‖)).re

theorem plane_norm (k : ℝ) (z : Plane) (t : ℝ) : ‖incidentPlane k z t‖ = 1 :=
  turn_unit _

theorem plane_pair (k : ℝ) (z x : Plane) (t : ℝ) :
    incidentPlane k z t * conj (incidentPlane k x t) =
    Helmholtz.Optimality.AngularParity.oscillation k (conj (Helmholtz.Concentration.Angular.coord (z-x))) 0 t := by
  have hc (u : ℝ) : conj (turn u) = turn (-u) := by simp only [turn_formula, Real.cos_neg, Real.sin_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, neg_mul, mul_neg]
  rw [incidentPlane,incidentPlane,hc,← turn_add,Helmholtz.Optimality.AngularParity.oscillation,ray_eq]
  congr 1
  simp [projection,Helmholtz.Concentration.Angular.coord]
  <;> ring

theorem plane_correlation {k : ℝ} (hk : 0 ≤ k) (z x : Plane) :
    (∫ t, incidentPlane k z t * conj (incidentPlane k x t) ∂arc) =
      2*(π:ℂ) * (radialReal k z x : ℂ) := by
  simp_rw [plane_pair]
  rw [← incident_arc,zeroth_incidence hk,Complex.norm_conj,Helmholtz.Concentration.Angular.coord_norm,
    radialReal,bessel_real]

theorem polar_scale (k : ℝ) : farPrefactor k = beta k := by
  change Complex.exp (((π / 4 : ℝ) : ℂ)*Complex.I) / (Real.sqrt (8*π*k):ℂ) = _
  unfold beta
  push_cast
  ring

theorem outgoing_scale {k : ℝ} (hk : 0 < k) :
    (alpha k)⁻¹ * farConstant k = scale k := by
  rw [far_factor,polar_scale,mul_comm (beta k),← mul_assoc]
  exact farfield_scale hk

variable {m : Measure Plane} [IsFiniteMeasure m]

theorem joined_plane (k : ℝ) (z : Plane) {v : Plane → ℂ}
    (hm : Measurable v) (hv : Integrable v m) :
    Integrable (Function.uncurry (joined k (incidentPlane k) z v)) (arc.prod m) := by
  have hi : Integrable (fun p : ℝ × Plane => ‖v p.2‖) (arc.prod m) := by
    have hc : Measurable (fun p : ℝ × Plane => ‖v p.2‖) := hm.norm.comp measurable_snd
    rw [integrable_prod_iff hc.aestronglyMeasurable]
    exact ⟨Eventually.of_forall (fun _ => hv.norm),integrable_const (μ := arc) (∫ y, ‖‖v y‖‖ ∂m)⟩
  have hc : Measurable (Function.uncurry (joined k (incidentPlane k) z v)) := by
    unfold Function.uncurry joined incidentPlane projection turn
    fun_prop
  refine (hi.const_mul ‖scale k‖).mono' hc.aestronglyMeasurable ?_
  filter_upwards with p
  change ‖incidentPlane k z p.1 * (scale k * (conj (incidentPlane k p.2 p.1) * v p.2))‖ ≤ _
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_conj,plane_norm,plane_norm,one_mul,one_mul]

theorem plane_column_jump {k : ℝ} (hk : 0 ≤ k) (y : Plane → Plane → ℝ) (z : Plane)
    {v : Plane → ℂ} (hm : Measurable v) (hv : Integrable v m)
    (ho : Integrable (fun x => outgoingKernel k (radialReal k z x) (y z x) * v x) m)
    (hi : Integrable (fun x => incomingKernel k (radialReal k z x) (y z x) * v x) m) :
    (∫ x, outgoingKernel k (radialReal k z x) (y z x) * v x ∂m) -
      (∫ x, incomingKernel k (radialReal k z x) (y z x) * v x ∂m) =
    ∫ t, incidentPlane k z t *
      (scale k * (∫ x, conj (incidentPlane k x t) * v x ∂m)) ∂arc :=
  column_jump k (incidentPlane k) (radialReal k) y z v
    (Eventually.of_forall (plane_correlation hk z)) ho hi (joined_plane k z hm hv)

/-- The real part of H₀ and its radial variable are identified only
off the diagonal. This is the scalar Hankel convention still to verify. -/
theorem green_pair {H : Helmholtz.Radial.Profile}
    (hRe : ∀ t : ℝ, 0 < t → (H 0 t).re = (bessel 0 t).re)
    {k : ℝ} (hk : 0 < k) (z x : Plane) (hz : ‖z-x‖ ≠ 0) :
    green H k ‖z-x‖ =
        outgoingKernel k (radialReal k z x) (H 0 (k*‖z-x‖)).im ∧
    conj (green H k ‖z-x‖) =
        incomingKernel k (radialReal k z x) (H 0 (k*‖z-x‖)).im := by
  let t := k*‖z-x‖
  have ht : 0 < t := mul_pos hk (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  have he : (k:ℂ)^2 * Complex.I / 4 * H 0 t =
      outgoingKernel k (radialReal k z x) (H 0 t).im := by
    have hj : radialReal k z x = (H 0 t).re := (hRe t ht).symm
    rw [hj,outgoingKernel,mul_comm Complex.I ((H 0 t).im:ℂ),Complex.re_add_im]
    ring
  rw [green,if_neg hz,abs_of_pos ht]
  refine ⟨he,?_⟩
  rw [he,outgoingKernel,incomingKernel]
  simp [map_ofNat,t,hk.ne']
  <;> ring

theorem physical_column_jump {H : Helmholtz.Radial.Profile}
    (hRe : ∀ t : ℝ, 0 < t → (H 0 t).re = (bessel 0 t).re)
    {k : ℝ} (hk : 0 < k) (z : Plane) (hz : ∀ᵐ x ∂m, ‖z-x‖ ≠ 0)
    {v : Plane → ℂ} (hm : Measurable v) (hv : Integrable v m)
    (ho : Integrable (fun x => green H k ‖z-x‖ * v x) m)
    (hi : Integrable (fun x => conj (green H k ‖z-x‖) * v x) m) :
    (∫ x, green H k ‖z-x‖ * v x ∂m) - (∫ x, conj (green H k ‖z-x‖) * v x ∂m) =
    ∫ t, incidentPlane k z t *
      (scale k * (∫ x, conj (incidentPlane k x t) * v x ∂m)) ∂arc := by
  let y := fun a b : Plane => (H 0 (k*‖a-b‖)).im
  have ho' : (fun x => green H k ‖z-x‖ * v x) =ᵐ[m]
      (fun x => outgoingKernel k (radialReal k z x) (y z x) * v x) := by
    filter_upwards [hz] with x hx
    exact congrArg (fun c => c * v x) (green_pair hRe hk z x hx).1
  have hi' : (fun x => conj (green H k ‖z-x‖) * v x) =ᵐ[m]
      (fun x => incomingKernel k (radialReal k z x) (y z x) * v x) := by
    filter_upwards [hz] with x hx
    exact congrArg (fun c => c * v x) (green_pair hRe hk z x hx).2
  rw [integral_congr_ae ho',integral_congr_ae hi']
  exact plane_column_jump hk.le y z hm hv (ho.congr ho') (hi.congr hi')

theorem kernel_integrable {z : Plane} (hi : Integrable (fun x => ‖z-x‖⁻¹) m)
    {K : Plane → ℂ} (hm : Measurable K) {A : ℝ}
    (hb : ∀ x, ‖K x‖^2 ≤ A^2 * ‖z-x‖⁻¹) (v : Lp ℂ 2 m) :
    Integrable (fun x => K x * v x) m := by
  have hv := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  refine ((hi.const_mul (A^2)).add hv).mono'
    (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)) ?_
  filter_upwards with x
  rw [norm_mul]
  change ‖K x‖ * ‖v x‖ ≤ A^2 * ‖z-x‖⁻¹ + ‖v x‖^2
  nlinarith [hb x,sq_nonneg (‖K x‖-‖v x‖),mul_nonneg (norm_nonneg (K x)) (norm_nonneg (v x))]

/-- Any finite measure with an integrable inverse-distance row and no
mass at the observation point is allowed. In particular this argument
does not take a pointwise trace of a general L² function. -/
theorem free_l2_jump {H : Helmholtz.Radial.Profile}
    (d : Helmholtz.Radial.Relations H) (h : Helmholtz.Radial.Nicholson H)
    (hRe : ∀ t : ℝ, 0 < t → (H 0 t).re = (bessel 0 t).re)
    {k : ℝ} (hk : 0 < k) (z : Plane) (hz : ∀ᵐ x ∂m, ‖z-x‖ ≠ 0)
    (hi : Integrable (fun x => ‖z-x‖⁻¹) m) (v : Lp ℂ 2 m) :
    (∫ x, green H k ‖z-x‖ * v x ∂m) - (∫ x, conj (green H k ‖z-x‖) * v x ∂m) =
    ∫ t, incidentPlane k z t *
      (scale k * (∫ x, conj (incidentPlane k x t) * v x ∂m)) ∂arc := by
  have hm : Measurable (fun x : Plane => green H k ‖z-x‖) :=
    (green_measurable d k).comp (by fun_prop : Measurable (fun x => ‖z-x‖))
  have hm' : Measurable (fun x : Plane => conj (green H k ‖z-x‖)) :=
    (show Continuous (fun a : ℂ => conj a) by fun_prop).measurable.comp hm
  have ho := kernel_integrable hi hm (A := strength k)
    (fun x => green_bound h hk (norm_nonneg _)) v
  have hinc := kernel_integrable hi hm' (A := strength k)
    (fun x => by rw [Complex.norm_conj]; exact green_bound h hk (norm_nonneg _)) v
  let g := (Lp.aestronglyMeasurable v).mk v
  have hg : Measurable g := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
  have he : (fun x => v x) =ᵐ[m] g := (Lp.aestronglyMeasurable v).ae_eq_mk
  have hc (f : Plane → ℂ) : (fun x => f x * v x) =ᵐ[m] (fun x => f x * g x) := by
    filter_upwards [he] with x hx using congrArg (fun u => f x * u) hx
  have hev (f : Plane → ℂ) : (∫ x, f x * v x ∂m) = ∫ x, f x * g x ∂m :=
    integral_congr_ae (hc f)
  rw [hev (fun x => green H k ‖z-x‖),hev (fun x => conj (green H k ‖z-x‖))]
  refine (physical_column_jump hRe hk z hz hg
    (((Lp.memLp v).integrable (by norm_num)).congr he) (ho.congr (hc _)) (hinc.congr (hc _))).trans ?_
  apply integral_congr_ae
  filter_upwards with t
  rw [hev (fun x => conj (incidentPlane k x t))]

theorem disk_l2_jump {H : Helmholtz.Radial.Profile}
    (d : Helmholtz.Radial.Relations H) (h : Helmholtz.Radial.Nicholson H)
    (hRe : ∀ t : ℝ, 0 < t → (H 0 t).re = (bessel 0 t).re)
    {k : ℝ} (hk : 0 < k) (z : Plane) (hz : z ∈ domain) (v : State) :
    (∫ x, green H k ‖z-x‖ * v x ∂μ) - (∫ x, conj (green H k ‖z-x‖) * v x ∂μ) =
    ∫ t, incidentPlane k z t *
      (scale k * (∫ x, conj (incidentPlane k x t) * v x ∂μ)) ∂arc :=
  free_l2_jump d h hRe hk z (diagonal_null z) (inverse_distance hz).1 v

#print axioms bessel_conj
#print axioms bessel_real
#print axioms zeroth_incidence
#print axioms plane_norm
#print axioms plane_pair
#print axioms plane_correlation
#print axioms polar_scale
#print axioms outgoing_scale
#print axioms joined_plane
#print axioms plane_column_jump
#print axioms green_pair
#print axioms physical_column_jump
#print axioms kernel_integrable
#print axioms free_l2_jump
#print axioms disk_l2_jump

end Helmholtz.Instability.FirstBorn.Kernels
end
