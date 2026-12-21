import InxFreeFlux

/-!
The free jump on an arbitrary finite restriction of planar volume.
The unit disk estimate alone is insufficient on the commutator annulus.
This generalizes the InxBall argument without dilating the medium.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology ComplexConjugate

namespace Helmholtz.Optimality.AngularParity.Disk.Wide.Regional
open Helmholtz.Concentration Helmholtz.Radial Helmholtz.Simple.CircularData

variable {D : Set Plane} [IsFiniteMeasure ((volume : Measure Plane).restrict D)]

theorem local_inverse (x : Plane) :
    Integrable (fun y ↦ ‖x-y‖⁻¹) (volume.restrict D) ∧
    (∫ y, ‖x-y‖⁻¹ ∂(volume.restrict D)) ≤ (mass + area (volume.restrict D)) := by
  obtain ⟨hi,he⟩ := shifted x
  have hh : Integrable (fun y ↦ singular (y-x)) (volume.restrict D) := hi.restrict
  have hb (y : Plane) : ‖x-y‖⁻¹ ≤ singular (y-x) + 1 := by
    rw [norm_sub_rev]
    by_cases h : y-x ∈ ballOne
    · rw [singular,if_pos h]
      linarith
    · have hn : 1 ≤ ‖y-x‖ := le_of_not_gt (fun h' ↦ h (inside.mpr h'))
      rw [singular,if_neg h,zero_add]
      exact inv_le_one_of_one_le₀ hn
  have hm : Measurable (fun y : Plane ↦ ‖x-y‖⁻¹) := by fun_prop
  have hf : Integrable (fun y ↦ ‖x-y‖⁻¹) (volume.restrict D) := by
    refine (hh.add (integrable_const (1:ℝ))).mono' hm.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖x-y‖⁻¹)]
    exact hb y
  have hs : (∫ y, singular (y-x) ∂(volume.restrict D)) ≤ mass :=
    (setIntegral_le_integral hi (Eventually.of_forall (fun y ↦ singular_pos (y-x)))).trans_eq he
  refine ⟨hf,?_⟩
  calc
    _ ≤ ∫ y, singular (y-x)+1 ∂(volume.restrict D) :=
      integral_mono hf (hh.add (integrable_const _)) hb
    _ ≤ _ := by
      rw [integral_add hh (integrable_const _),integral_const,smul_eq_mul,mul_one]
      exact add_le_add hs le_rfl

theorem local_rows : GoodRows (volume.restrict D) := by
  filter_upwards with x
  have hv : ∀ᵐ y : Plane ∂volume, y ≠ x := ae_iff.mpr (by simp)
  refine ⟨?_,(local_inverse (D := D) x).1⟩
  filter_upwards [ae_restrict_of_ae hv] with y hy
  exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy.symm)

theorem inverse_product :
    Integrable (fun p : Plane × Plane ↦ ‖p.1-p.2‖⁻¹) ((volume.restrict D).prod (volume.restrict D)) := by
  let f (p : Plane × Plane) := ‖p.1-p.2‖⁻¹
  have hm : Measurable f := by unfold f; fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards with x
    exact (local_inverse (D := D) x).1
  · have hi : Measurable (fun x ↦ ∫ y, ‖f (x,y)‖ ∂(volume.restrict D)) :=
      hm.norm.stronglyMeasurable.integral_prod_right'.measurable
    refine (integrable_const (mass + area (volume.restrict D))).mono' hi.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
    refine le_trans ?_ (local_inverse (D := D) x).2
    exact le_of_eq (integral_congr_ae (Eventually.of_forall (fun y =>
      Real.norm_of_nonneg (by unfold f; positivity : 0 ≤ f (x,y)))))

theorem paired_integrable {K : ℝ → ℂ} (hm : Measurable K) {A : ℝ}
    (hb : ∀ r : ℝ, 0 ≤ r → ‖K r‖^2 ≤ A^2 * r⁻¹)
    {u v : Plane → ℂ} (hu : Measurable u) (hv : Measurable v)
    (hu₂ : Integrable (fun x ↦ ‖u x‖^2) (volume.restrict D)) (hv₂ : Integrable (fun x ↦ ‖v x‖^2) (volume.restrict D)) :
    Integrable (fun p : Plane × Plane ↦ (K ‖p.1-p.2‖ * u p.2) * v p.1) ((volume.restrict D).prod (volume.restrict D)) := by
  have hprod : Integrable (fun p : Plane × Plane ↦ ‖v p.1‖^2 * ‖u p.2‖^2)
      ((volume.restrict D).prod (volume.restrict D)) := by
    have hmeas : Measurable (fun p : Plane × Plane ↦ ‖v p.1‖^2 * ‖u p.2‖^2) := by
      fun_prop
    rw [integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall (fun x ↦ hu₂.const_mul (‖v x‖^2)),?_⟩
    have he (x : Plane) :
        (∫ y, ‖‖v x‖^2 * ‖u y‖^2‖ ∂(volume.restrict D)) = ‖v x‖^2 * (∫ y, ‖u y‖^2 ∂(volume.restrict D)) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall (fun y ↦ Real.norm_of_nonneg (by positivity)))
    simpa only [he] using hv₂.mul_const (∫ y, ‖u y‖^2 ∂(volume.restrict D))
  have hc : Measurable (fun p : Plane × Plane ↦ (K ‖p.1-p.2‖ * u p.2) * v p.1) := by
    fun_prop
  refine (((inverse_product (D := D)).const_mul (A^2)).add hprod).mono' hc.aestronglyMeasurable ?_
  filter_upwards with p
  rw [norm_mul,norm_mul]
  change ‖K ‖p.1-p.2‖‖ * ‖u p.2‖ * ‖v p.1‖ ≤
    A^2 * ‖p.1-p.2‖⁻¹ + ‖v p.1‖^2 * ‖u p.2‖^2
  have hp := mul_nonneg (norm_nonneg (K ‖p.1-p.2‖))
    (mul_nonneg (norm_nonneg (u p.2)) (norm_nonneg (v p.1)))
  nlinarith [hb _ (norm_nonneg (p.1-p.2)),
    sq_nonneg (‖K ‖p.1-p.2‖‖ - ‖u p.2‖ * ‖v p.1‖)]

theorem row_congr (K : ℝ → ℂ) {u v : Plane → ℂ} (he : u =ᵐ[(volume.restrict D)] v) (x : Plane) :
    (∫ y, K ‖x-y‖ * u y ∂(volume.restrict D)) = ∫ y, K ‖x-y‖ * v y ∂(volume.restrict D) :=
  integral_congr_ae (he.mono (fun y hy ↦ congrArg (fun a ↦ K ‖x-y‖ * a) hy))

theorem measurable_column (u : Field (volume.restrict D)) :
    ∃ f : Plane → ℂ, Measurable f ∧ (fun x ↦ u x) =ᵐ[(volume.restrict D)] f ∧
      Integrable (fun x ↦ ‖f x‖^2) (volume.restrict D) := by
  let f := (Lp.aestronglyMeasurable u).mk u
  have he : (fun x ↦ u x) =ᵐ[(volume.restrict D)] f := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  refine ⟨f,(Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable,he,hi.congr ?_⟩
  filter_upwards [he] with x hx
  rw [hx]

theorem kernel_reciprocal {H : Profile} (d : Relations H) (h : Nicholson H)
    {k : ℝ} (hk : 0 < k) {G : EndField (volume.restrict D)} (hG : FreeGreen H k G) :
    Reciprocal G := by
  intro x y
  obtain ⟨u,hu,hx,hu₂⟩ := measurable_column x
  obtain ⟨v,hv,hy,hv₂⟩ := measurable_column y
  have hi := paired_integrable (green_measurable d k)
    (fun r hr ↦ green_bound h hk hr) hv hu hv₂ hu₂
  have he (a b : Field (volume.restrict D)) (u v : Plane → ℂ)
      (ha : (fun z ↦ a z) =ᵐ[(volume.restrict D)] u) (hb : (fun z ↦ b z) =ᵐ[(volume.restrict D)] v) :
      (k:ℂ)^2 * couple a (G b) =
        ∫ z, ∫ w, (green H k ‖z-w‖ * v w) * u z ∂(volume.restrict D) ∂(volume.restrict D) := by
    rw [couple_integral,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ha,hG b] with z hz h₀
    rw [hz,mul_comm (u z),← mul_assoc,h₀,row_congr _ hb,integral_mul_const]
  apply mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hk.ne' : (k:ℂ) ≠ 0))
  rw [he x y u v hx hy,he y x v u hy hx]
  let f (z w : Plane) := (green H k ‖z-w‖ * v w) * u z
  have hs : (∫ z, ∫ w, f z w ∂(volume.restrict D) ∂(volume.restrict D)) =
      ∫ w, ∫ z, f z w ∂(volume.restrict D) ∂(volume.restrict D) := integral_integral_swap (f := f) hi
  refine hs.trans ?_
  refine integral_congr_ae ?_
  filter_upwards with w
  refine integral_congr_ae ?_
  filter_upwards with z
  unfold f
  rw [norm_sub_rev]
  ring


theorem flux {H : Profile} (d : Relations H) (h : Nicholson H)
    (hRe : ∀ t : ℝ, 0 < t → (H 0 t).re = (bessel 0 t).re)
    {k r : ℝ} (hk : 0 < k) {G : EndField (volume.restrict D)}
    (hG : FreeGreen H k G) (hz : ∀ᵐ z ∂volume.restrict D, ‖z‖ ≤ r) :
    FreeFlux k G :=
  flux_from_green d h hRe hk hG (kernel_reciprocal d h hk hG) local_rows hz

#print axioms local_inverse
#print axioms local_rows
#print axioms inverse_product
#print axioms paired_integrable
#print axioms row_congr
#print axioms measurable_column
#print axioms kernel_reciprocal
#print axioms flux

end Helmholtz.Optimality.AngularParity.Disk.Wide.Regional
end
