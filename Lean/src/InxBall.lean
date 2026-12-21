import InxFreeFlux

/-!
TeX 1457–1472. Construct the full B₁ volume kernel with respect to
Lebesgue measure. The inverse distance is split on a translated unit
ball and its complement. There is no small-contrast hypothesis.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration

def unitDisk : Measure Plane := volume.restrict ballOne

instance unitDisk_finite : IsFiniteMeasure unitDisk where
  measure_univ_lt_top := by
    rw [unitDisk,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact ball_bound

theorem unit_ae : ∀ᵐ x ∂unitDisk, ‖x‖ ≤ 1 := by
  filter_upwards [ae_restrict_mem ball_meas] with x hx
  exact (inside.mp hx).le

def diskMass := mass + area unitDisk

theorem mass_positive : 0 ≤ diskMass :=
  add_nonneg mass_nonneg ENNReal.toReal_nonneg

theorem unit_inverse (x : Plane) :
    Integrable (fun y => ‖x-y‖⁻¹) unitDisk ∧
    (∫ y, ‖x-y‖⁻¹ ∂unitDisk) ≤ diskMass := by
  obtain ⟨hi,he⟩ := shifted x
  have hh : Integrable (fun y => singular (y-x)) unitDisk := hi.restrict
  have hb (y : Plane) : ‖x-y‖⁻¹ ≤ singular (y-x) + 1 := by
    rw [norm_sub_rev]
    by_cases h : y-x ∈ ballOne
    · rw [singular,if_pos h]
      linarith
    · have hn : 1 ≤ ‖y-x‖ := le_of_not_gt (fun h' => h (inside.mpr h'))
      rw [singular,if_neg h,zero_add]
      exact inv_le_one_of_one_le₀ hn
  have hm : Measurable (fun y : Plane => ‖x-y‖⁻¹) := by fun_prop
  have hf : Integrable (fun y => ‖x-y‖⁻¹) unitDisk := by
    refine (hh.add (integrable_const (1:ℝ))).mono' hm.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖x-y‖⁻¹)]
    exact hb y
  have hs : (∫ y, singular (y-x) ∂unitDisk) ≤ mass :=
    (setIntegral_le_integral hi (Eventually.of_forall (fun y => singular_pos (y-x)))).trans_eq he
  refine ⟨hf,?_⟩
  calc
    _ ≤ ∫ y, singular (y-x)+1 ∂unitDisk :=
      integral_mono hf (hh.add (integrable_const _)) hb
    _ ≤ _ := by
      rw [integral_add hh (integrable_const _),integral_const,smul_eq_mul,mul_one]
      exact add_le_add hs le_rfl

theorem unit_rows : GoodRows unitDisk := by
  filter_upwards with x
  have hv : ∀ᵐ y : Plane ∂volume, y ≠ x := ae_iff.mpr (by simp)
  refine ⟨?_,(unit_inverse x).1⟩
  filter_upwards [ae_restrict_of_ae hv] with y hy
  exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy.symm)

theorem inverse_product :
    Integrable (fun p : Plane × Plane => ‖p.1-p.2‖⁻¹) (unitDisk.prod unitDisk) := by
  let f (p : Plane × Plane) := ‖p.1-p.2‖⁻¹
  have hm : Measurable f := by unfold f; fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards with x
    exact (unit_inverse x).1
  · have hi : Measurable (fun x => ∫ y, ‖f (x,y)‖ ∂unitDisk) :=
      hm.norm.stronglyMeasurable.integral_prod_right'.measurable
    refine (integrable_const diskMass).mono' hi.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    refine le_trans ?_ (unit_inverse x).2
    exact le_of_eq (integral_congr_ae (Eventually.of_forall (fun y =>
      Real.norm_of_nonneg (by unfold f; positivity : 0 ≤ f (x,y)))))

theorem paired_integrable {K : ℝ → ℂ} (hm : Measurable K) {A : ℝ}
    (hb : ∀ r : ℝ, 0 ≤ r → ‖K r‖^2 ≤ A^2 * r⁻¹)
    {u v : Plane → ℂ} (hu : Measurable u) (hv : Measurable v)
    (hu₂ : Integrable (fun x => ‖u x‖^2) unitDisk) (hv₂ : Integrable (fun x => ‖v x‖^2) unitDisk) :
    Integrable (fun p : Plane × Plane => (K ‖p.1-p.2‖ * u p.2) * v p.1) (unitDisk.prod unitDisk) := by
  have hprod : Integrable (fun p : Plane × Plane => ‖v p.1‖^2 * ‖u p.2‖^2)
      (unitDisk.prod unitDisk) := by
    have hmeas : Measurable (fun p : Plane × Plane => ‖v p.1‖^2 * ‖u p.2‖^2) := by
      fun_prop
    rw [integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall (fun x => hu₂.const_mul (‖v x‖^2)),?_⟩
    have he (x : Plane) :
        (∫ y, ‖‖v x‖^2 * ‖u y‖^2‖ ∂unitDisk) = ‖v x‖^2 * (∫ y, ‖u y‖^2 ∂unitDisk) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall (fun y => Real.norm_of_nonneg (by positivity)))
    simpa only [he] using hv₂.mul_const (∫ y, ‖u y‖^2 ∂unitDisk)
  have hc : Measurable (fun p : Plane × Plane => (K ‖p.1-p.2‖ * u p.2) * v p.1) := by
    fun_prop
  refine ((inverse_product.const_mul (A^2)).add hprod).mono' hc.aestronglyMeasurable ?_
  filter_upwards with p
  rw [norm_mul,norm_mul]
  change ‖K ‖p.1-p.2‖‖ * ‖u p.2‖ * ‖v p.1‖ ≤
    A^2 * ‖p.1-p.2‖⁻¹ + ‖v p.1‖^2 * ‖u p.2‖^2
  have hp := mul_nonneg (norm_nonneg (K ‖p.1-p.2‖))
    (mul_nonneg (norm_nonneg (u p.2)) (norm_nonneg (v p.1)))
  nlinarith [hb _ (norm_nonneg (p.1-p.2)),
    sq_nonneg (‖K ‖p.1-p.2‖‖ - ‖u p.2‖ * ‖v p.1‖)]

theorem row_congr (K : ℝ → ℂ) {u v : Plane → ℂ} (he : u =ᵐ[unitDisk] v) (x : Plane) :
    (∫ y, K ‖x-y‖ * u y ∂unitDisk) = ∫ y, K ‖x-y‖ * v y ∂unitDisk :=
  integral_congr_ae (he.mono (fun y hy => congrArg (fun a => K ‖x-y‖ * a) hy))

theorem measurable_column (u : Field unitDisk) :
    ∃ f : Plane → ℂ, Measurable f ∧ (fun x => u x) =ᵐ[unitDisk] f ∧
      Integrable (fun x => ‖f x‖^2) unitDisk := by
  let f := (Lp.aestronglyMeasurable u).mk u
  have he : (fun x => u x) =ᵐ[unitDisk] f := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  refine ⟨f,(Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable,he,hi.congr ?_⟩
  filter_upwards [he] with x hx
  rw [hx]

theorem kernel_reciprocal {H : Profile} (d : Relations H) (h : Nicholson H)
    {k : ℝ} (hk : 0 < k) {G : EndField unitDisk} (hG : FreeGreen H k G) :
    Reciprocal G := by
  intro x y
  obtain ⟨u,hu,hx,hu₂⟩ := measurable_column x
  obtain ⟨v,hv,hy,hv₂⟩ := measurable_column y
  have hi := paired_integrable (green_measurable d k)
    (fun r hr => green_bound h hk hr) hv hu hv₂ hu₂
  have he (a b : Field unitDisk) (u v : Plane → ℂ)
      (ha : (fun z => a z) =ᵐ[unitDisk] u) (hb : (fun z => b z) =ᵐ[unitDisk] v) :
      (k:ℂ)^2 * couple a (G b) =
        ∫ z, ∫ w, (green H k ‖z-w‖ * v w) * u z ∂unitDisk ∂unitDisk := by
    rw [couple_integral,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ha,hG b] with z hz h₀
    rw [hz,mul_comm (u z),← mul_assoc,h₀,row_congr _ hb,integral_mul_const]
  apply mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hk.ne' : (k:ℂ) ≠ 0))
  rw [he x y u v hx hy,he y x v u hy hx]
  let f (z w : Plane) := (green H k ‖z-w‖ * v w) * u z
  have hs : (∫ z, ∫ w, f z w ∂unitDisk ∂unitDisk) =
      ∫ w, ∫ z, f z w ∂unitDisk ∂unitDisk := integral_integral_swap (f := f) hi
  refine hs.trans ?_
  refine integral_congr_ae ?_
  filter_upwards with w
  refine integral_congr_ae ?_
  filter_upwards with z
  unfold f
  rw [norm_sub_rev]
  ring

theorem unit_flux {H : Profile} (d : Relations H) (h : Nicholson H)
    (hRe : ∀ t : ℝ, 0 < t → (H 0 t).re = (bessel 0 t).re)
    {k : ℝ} (hk : 0 < k) {G : EndField unitDisk} (hG : FreeGreen H k G) :
    FreeFlux k G :=
  flux_from_green d h hRe hk hG (kernel_reciprocal d h hk hG) unit_rows unit_ae

#print axioms unit_ae
#print axioms mass_positive
#print axioms unit_inverse
#print axioms unit_rows
#print axioms inverse_product
#print axioms paired_integrable
#print axioms row_congr
#print axioms measurable_column
#print axioms kernel_reciprocal
#print axioms unit_flux

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
