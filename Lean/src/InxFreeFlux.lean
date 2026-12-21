import InxJump
import DiskAdjoint

/-!
TeX 482–488 and 1459. A finite spatial measure with integrable
inverse-distance rows and no diagonal mass. The kernel in DiskFree
already contains k², but G in VolumeEquation is the unscaled resolver.
The factors k² cancel only after excluding k=0.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration
open Helmholtz.Instability.FirstBorn.Kernels

variable {ν : Measure Plane} [IsFiniteMeasure ν]

def FreeGreen (H : Profile) (k : ℝ) (G : EndField ν) : Prop :=
  ∀ x : Field ν, ∀ᵐ z ∂ν,
    (k:ℂ)^2 * G x z = ∫ y, green H k ‖z-y‖ * x y ∂ν

def GoodRows (ν : Measure Plane) : Prop :=
  ∀ᵐ z ∂ν, (∀ᵐ y ∂ν, ‖z-y‖ ≠ 0) ∧ Integrable (fun y => ‖z-y‖⁻¹) ν

theorem pair_spectrum (k : ℝ) (x : Field ν) (t : ℝ) :
    couple (outgoing ν k t) x = ∫ z, conj (incidentPlane k z t) * x z ∂ν := by
  rw [couple_integral]
  refine integral_congr_ae ?_
  filter_upwards [outgoing_value ν k t] with z hz
  rw [hz,incidentPlane,neg_mul]
  simp [turn_formula, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem free_jump_point {H : Profile} (hd : Relations H) (h : Nicholson H)
    (hRe : ∀ t : ℝ, 0 < t → (H 0 t).re = (bessel 0 t).re)
    {k : ℝ} (hk : 0 < k) {G : EndField ν} (hf : FreeGreen H k G)
    (hr : GoodRows ν) (x : Field ν) :
    ∀ᵐ z ∂ν,
      ((k:ℂ)^2 • (G x - barField (G (barField x))) : Field ν) z =
        ∫ t, incidentPlane k z t * (scale k * couple (outgoing ν k t) x) ∂arc := by
  filter_upwards [hr,hf x,hf (barField x),bar_point (G (barField x)),
    Lp.coeFn_sub (G x) (barField (G (barField x))),
    Lp.coeFn_smul ((k:ℂ)^2) (G x - barField (G (barField x)))]
    with z hz ho hi hb hc hs
  have he : (k:ℂ)^2 * conj (G (barField x) z) =
      ∫ y, conj (green H k ‖z-y‖) * x y ∂ν := by
    calc
      _ = conj ((k:ℂ)^2 * G (barField x) z) := by simp
      _ = _ := by
        rw [hi,← integral_conj]
        refine integral_congr_ae ?_
        filter_upwards [bar_point x] with y hy
        simp [hy]
  rw [hs,Pi.smul_apply,smul_eq_mul,hc,Pi.sub_apply,hb,mul_sub,ho,he]
  simp_rw [pair_spectrum]
  exact free_l2_jump hd h hRe hk z hz.1 hz.2 x

theorem unit_integrable {f : ℝ → ℂ} (hf : Continuous f) : Integrable f arc :=
  (hf.integrableOn_Icc (a := 0) (b := 2*Real.pi)).mono_set Ioc_subset_Icc_self

theorem spectral_continuous {k r : ℝ} (hk : 0 < k)
    (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ r) (x : Field ν) :
    Continuous (fun t => couple (outgoing ν k t) x) := by
  have he : (fun t => couple (outgoing ν k t) x) =
      fun t => inner ℂ (barField x) (outgoing ν k t) := funext fun _ => couple_symm _ _
  rw [he]
  exact continuous_const.inner (expansion_both ν hk.le hz).1.1

theorem weighted_pair_integrable {g : Plane → ℂ} (hm : Measurable g) (hg : Integrable g ν)
    {f : ℝ → ℂ} (hf : Continuous f) (k : ℝ) :
    Integrable (fun p : ℝ × Plane =>
      conj (g p.2) * (incidentPlane k p.2 p.1 * f p.1)) (arc.prod ν) := by
  have hh : Integrable (fun p : ℝ × Plane => ‖g p.2‖ * ‖f p.1‖) (arc.prod ν) := by
    have he : Measurable (fun p : ℝ × Plane => ‖g p.2‖ * ‖f p.1‖) :=
      (hm.norm.comp measurable_snd).mul (hf.measurable.norm.comp measurable_fst)
    rw [integrable_prod_iff he.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun t => hg.norm.mul_const ‖f t‖,?_⟩
    have h₁ : (fun t => ∫ x, ‖‖g x‖ * ‖f t‖‖ ∂ν) =
        fun t => (∫ x, ‖g x‖ ∂ν) * ‖f t‖ := by
      funext t
      simp_rw [norm_mul,norm_norm,integral_mul_const]
    rw [h₁]
    exact (unit_integrable hf).norm.const_mul _
  have hc : Measurable (fun p : ℝ × Plane =>
      conj (g p.2) * (incidentPlane k p.2 p.1 * f p.1)) := by
    unfold incidentPlane projection turn
    fun_prop
  refine hh.mono' hc.aestronglyMeasurable ?_
  filter_upwards with p
  rw [norm_mul,Complex.norm_conj,norm_mul,plane_norm,one_mul]

theorem free_pairing {k : ℝ} (x y : Field ν)
    {f : ℝ → ℂ} (hf : Continuous f)
    (hy : ∀ᵐ z ∂ν, y z = ∫ t, incidentPlane k z t * f t ∂arc) :
    inner ℂ x y = ∫ t, conj (couple (outgoing ν k t) x) * f t ∂arc := by
  let g := (Lp.aestronglyMeasurable x).mk x
  have hm : Measurable g := (Lp.aestronglyMeasurable x).stronglyMeasurable_mk.measurable
  have he : (fun z => x z) =ᵐ[ν] g := (Lp.aestronglyMeasurable x).ae_eq_mk
  have hg : Integrable g ν := ((Lp.memLp x).integrable (by norm_num)).congr he
  have hs := weighted_pair_integrable hm hg hf k
  calc
    _ = ∫ z, (∫ t, conj (g z) * (incidentPlane k z t * f t) ∂arc) ∂ν := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hy,he] with z hyz hx
      rw [complex_pair,hx,hyz,integral_const_mul]
    _ = ∫ t, (∫ z, conj (g z) * (incidentPlane k z t * f t) ∂ν) ∂arc :=
      (integral_integral_swap hs).symm
    _ = _ := by
      refine integral_congr_ae ?_
      filter_upwards with t
      rw [pair_spectrum,← integral_conj,← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [he] with z hx
      simp [hx]
      <;> ring

theorem imaginary_jump {k : ℝ} (hk : 0 < k) {w : ℂ} {e : ℝ}
    (he : (k:ℂ)^2 * (w - conj w) = scale k * (e:ℂ)) :
    e = 8 * π * w.im := by
  have hk' : (k:ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hk.ne')
  have hπ : (4:ℂ) * (π:ℂ) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')
  rw [scale,mul_assoc] at he
  have hi := mul_left_cancel₀ hk' he
  rw [div_mul_eq_mul_div,eq_div_iff hπ] at hi
  have hh := congrArg Complex.im hi
  simp [Complex.mul_im] at hh
  linarith

theorem conjugate_green_pair {G : EndField ν} (hg : Reciprocal G)
    (x : Field ν) :
    inner ℂ x (barField (G (barField x))) = conj (inner ℂ x (G x)) := by
  rw [← diagonal_real_structure hg x]
  have h := couple_bar x (G (barField x))
  unfold couple at h
  rw [bar_involution] at h
  exact h

theorem flux_from_green {H : Profile} (hd : Relations H) (h : Nicholson H)
    (hRe : ∀ t : ℝ, 0 < t → (H 0 t).re = (bessel 0 t).re)
    {k r : ℝ} (hk : 0 < k) {G : EndField ν}
    (hf : FreeGreen H k G) (hg : Reciprocal G) (hr : GoodRows ν)
    (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ r) : FreeFlux k G := by
  intro x
  have hc := spectral_continuous hk hz x
  let y := (k:ℂ)^2 • (G x - barField (G (barField x)))
  have he := free_pairing (k := k) x y
    (f := fun t => scale k * couple (outgoing ν k t) x) (continuous_const.mul hc)
    (free_jump_point hd h hRe hk hf hr x)
  have hi : Integrable (fun t => ‖couple (outgoing ν k t) x‖^2) arc :=
    ((hc.norm.pow 2).integrableOn_Icc (a := 0) (b := 2*π)).mono_set Ioc_subset_Icc_self
  have hc' : (∫ t, ((‖couple (outgoing ν k t) x‖^2:ℝ):ℂ) ∂arc) =
      ((∫ t, ‖couple (outgoing ν k t) x‖^2 ∂arc : ℝ) : ℂ) := by
    first
    | exact Complex.ofRealCLM.integral_comp_comm hi
    | exact (Complex.ofRealCLM.integral_comp_comm hi).symm
  refine imaginary_jump hk ?_
  unfold y at he
  rw [inner_smul_right,inner_sub_right,conjugate_green_pair hg] at he
  refine he.trans ?_
  change _ = scale k * ((∫ t, ‖couple (outgoing ν k t) x‖^2 ∂arc : ℝ) : ℂ)
  rw [← hc',← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards with t
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

#print axioms pair_spectrum
#print axioms free_jump_point
#print axioms unit_integrable
#print axioms spectral_continuous
#print axioms weighted_pair_integrable
#print axioms free_pairing
#print axioms imaginary_jump
#print axioms conjugate_green_pair
#print axioms flux_from_green

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
