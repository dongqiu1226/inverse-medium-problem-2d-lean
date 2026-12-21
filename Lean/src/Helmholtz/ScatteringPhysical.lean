import Helmholtz.ForwardModel
import Helmholtz.Scattering
import Helmholtz.Bessel

/-!
L484–510 and L1103–1125. Identify angular conventions, the free
correlation and the weight in the measured square norm. The propagation
of a volume source to its far field is an explicit analytic premise.
-/
noncomputable section

open Set MeasureTheory Filter
open scoped Real ComplexConjugate
open Helmholtz.Data Helmholtz.Nontrapping Helmholtz.Acoustic

namespace Helmholtz.ScatteringPhysical

/-- Polar form of the Euclidean dot product, also valid at the origin. -/
theorem direction_inner (x : Helmholtz.Data.Plane) (t : ℝ) :
    inner ℝ x (direction t) = ‖x‖ * Real.cos (t - (chart x).arg) := by
  rw [direction, angular_inner, Real.cos_sub, ← chart.norm_map x,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [Complex.mul_re, Complex.mul_im, -Complex.ofReal_cos, -Complex.ofReal_sin]
  rw [← chart.norm_map x]
  linear_combination -Real.cos t * Complex.norm_mul_cos_arg (chart x) -
    Real.sin t * Complex.norm_mul_sin_arg (chart x)

/-- The reflected observation angle in (identity) really represents −x̂. -/
theorem antipodal (t : ℝ) : direction (t + π) = -direction t := by
  rw [direction, direction, Complex.ofReal_add, add_mul, Complex.exp_add,
    Complex.exp_pi_mul_I, mul_neg_one, map_neg]

theorem incident_correlation (k t : ℝ) (x y : Helmholtz.Data.Plane) :
    incident k t x * conj (incident k t y) = incident k t (x - y) := by
  rw [incident, incident, ← Complex.exp_conj, ← Complex.exp_add, incident,
    inner_sub_left]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]
  congr 1
  ring

/-- L484. The free correlation with probability measure dt/(2π).
The identification of J₀ with 4 Im G₁ is a separate Hankel identity. -/
theorem free_correlation (k : ℝ) (x y : Helmholtz.Data.Plane) :
    Scattering.angularMean (fun t => incident k t x * conj (incident k t y)) =
      Bessel.J 0 (k * ‖x - y‖) := by
  have eq (t : ℝ) : incident k t x * conj (incident k t y) =
      Complex.exp (((k * ‖x - y‖ * Real.cos (t - (chart (x - y)).arg) : ℝ) : ℂ)
        * Complex.I) := by
    rw [incident_correlation, incident, direction_inner]
    congr 1
    push_cast
    ring
  unfold Scattering.angularMean
  simp_rw [eq]
  simpa only [Int.cast_zero, zero_mul, Complex.exp_zero, mul_one, zpow_zero, one_mul]
    using Bessel.jacobi_anger 0 (k * ‖x - y‖) (chart (x - y)).arg

/-- Expansions subtract with a uniform O(1/r) error in direction. -/
theorem subtract_expansions {k : ℝ} {v w : Helmholtz.Data.Plane → ℂ} {p q : ℝ → ℂ}
    (hv : expansion k v p) (hw : expansion k w q) :
    expansion k (v - w) (p - q) := by
  obtain ⟨C, hC, he⟩ := hv
  obtain ⟨D, hD, hf⟩ := hw
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  filter_upwards [he, hf] with r hr hs
  intro t
  have ht : demodulated k (v - w) t r - (p - q) t =
      (demodulated k v t r - p t) - (demodulated k w t r - q t) := by
    simp only [demodulated, Pi.sub_apply, mul_sub]
    abel
  rw [ht, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hr t) (hs t))

/-- Coefficient in the paper with the stated arc-length convention. -/
def coeff (k : ℝ) : ℂ :=
  Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I) *
    ((k * Real.sqrt k / Real.sqrt (8 * π) : ℝ) : ℂ)

theorem coeff_sq {k : ℝ} (hk : 0 ≤ k) : ‖coeff k‖ ^ 2 = k ^ 3 / (8 * π) := by
  rw [coeff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), div_pow, mul_pow,
    Real.sq_sqrt hk, Real.sq_sqrt (by positivity)]
  ring

/-- P is expressed in reflected observation coordinates. Values of its
representative on null sets play no role. -/
theorem difference_in_Lp {k : ℝ} {v w : ℝ → Helmholtz.Data.Plane → ℂ} {F G P : Pattern}
    (hv : represents k v F) (hw : represents k w G)
    (b : ℝ × ℝ → ℂ) (rep : b =ᵐ[arcPair] (P : ℝ × ℝ → ℂ))
    (propagate : ∀ d, expansion k (v d - w d) (fun t => coeff k * b (t,d))) :
    F - G = coeff k • P := by
  obtain ⟨p, hp, ep⟩ := hv
  obtain ⟨q, hq, eq⟩ := hw
  have he (z : ℝ × ℝ) : p z - q z = coeff k * b z :=
    congrFun (coefficient_unique (subtract_expansions (hp z.2) (hq z.2))
      (propagate z.2)) z.1
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub F G, Lp.coeFn_smul (coeff k) P, ep, eq, rep]
    with z hsub hscale hF hG hP
  rw [hsub, hscale, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hF, ← hG, ← hP, he]

/-- Arc length in both variables gives the exact factor 2/π once
each field synthesis uses dσ. No division by the observed error is
needed, including when the two data sets coincide. -/
theorem data_identity {k : ℝ} (hk : 0 ≤ k) {F G P : Pattern}
    (h : F - G = coeff k • P) :
    k ^ 3 * (‖P‖ / (2 * π)) ^ 2 = (2 / π) * ‖F - G‖ ^ 2 := by
  rw [h, norm_smul, mul_pow, coeff_sq hk]
  field_simp [Real.pi_ne_zero] <;> ring

def field (k : ℝ) (v : ℝ → Helmholtz.Data.Plane → ℂ) (θ : ℝ) : Helmholtz.Data.Plane → ℂ :=
  incident k θ + v θ

def integrand (k : ℝ) (v w : ℝ → Helmholtz.Data.Plane → ℂ) (f : Helmholtz.Data.Plane → ℂ)
    (z : ℝ × ℝ) (x : Helmholtz.Data.Plane) : ℂ :=
  f x * field k v (z.1 + π) x * field k w z.2 x

def productKernel (k : ℝ) (v w : ℝ → Helmholtz.Data.Plane → ℂ) (f : Helmholtz.Data.Plane → ℂ)
    (z : ℝ × ℝ) : ℂ :=
  ∫ x in Metric.ball (0 : Helmholtz.Data.Plane) 1, integrand k v w f z x

/-- The physical integrand is integrable on the disk for classical
total fields. The bound is local and needs no behavior at infinity. -/
theorem integrable_pair {k : ℝ} {a b : Medium} {v w : ℝ → Helmholtz.Data.Plane → ℂ}
    (hv : ∀ θ, solution a k θ (v θ)) (hw : ∀ θ, solution b k θ (w θ))
    (z : ℝ × ℝ) :
    IntegrableOn (integrand k v w (mediumDifference a b) z) (Metric.ball (0 : Helmholtz.Data.Plane) 1) := by
  have h₁ : Continuous (field k v (z.1 + π)) := (hv (z.1 + π)).1.continuous
  have h₂ : Continuous (field k w z.2) := (hw z.2).1.continuous
  have h₃ : Continuous (mediumDifference a b) :=
    Complex.ofRealCLM.continuous.comp (a.cont.sub b.cont)
  have hc : Continuous (integrand k v w (mediumDifference a b) z) := (h₃.mul h₁).mul h₂
  exact (hc.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : Helmholtz.Data.Plane) 1)).mono_set Metric.ball_subset_closedBall

/-! The free volume equation and symmetry suffice for the bilinear
identity. Only one integrable Green pairing is needed per pair of
directions. This also avoids assuming a transpose on the L² space. -/

abbrev diskMeasure : Measure Helmholtz.Data.Plane := volume.restrict (Metric.ball (0 : Helmholtz.Data.Plane) 1)

def source (k : ℝ) (a : Medium) (v : ℝ → Helmholtz.Data.Plane → ℂ) (d : ℝ) (x : Helmholtz.Data.Plane) : ℂ :=
  ((a.n x : ℂ) - 1) * field k v d x

def single (k : ℝ) (a : Medium) (v : ℝ → Helmholtz.Data.Plane → ℂ) (t d : ℝ) : ℂ :=
  ∫ x, incident k (t + π) x * source k a v d x ∂diskMeasure

/-- G represents k² times the symmetric free Green kernel. The other
analytic input is the far field of a single volume potential. -/
structure VolumeSolution (k : ℝ) (a : Medium) (v : ℝ → Helmholtz.Data.Plane → ℂ)
    (G : Helmholtz.Data.Plane → Helmholtz.Data.Plane → ℂ) : Prop where
  solves : ∀ θ, solution a k θ (v θ)
  volumeEq : ∀ d, ∀ᵐ x ∂diskMeasure,
    v d x = ∫ y, G x y * source k a v d y ∂diskMeasure
  far : ∀ d, expansion k (v d) (fun t => coeff k * single k a v t d)

theorem single_integrable {k : ℝ} {a : Medium} {v : ℝ → Helmholtz.Data.Plane → ℂ}
    (hv : ∀ θ, solution a k θ (v θ)) (t d : ℝ) :
    Integrable (fun x => incident k (t + π) x * source k a v d x) diskMeasure := by
  have hi : Continuous (incident k (t + π)) := by
    have h := (hv (t + π)).1.continuous.sub (hv (t + π)).2.1.continuous
    simpa only [add_sub_cancel_right] using h
  have hs : Continuous (source k a v d) :=
    ((Complex.ofRealCLM.continuous.comp a.cont).sub continuous_const).mul
      (hv d).1.continuous
  exact ((hi.mul hs).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : Helmholtz.Data.Plane) 1)).mono_set Metric.ball_subset_closedBall

def greenProduct (G : Helmholtz.Data.Plane → Helmholtz.Data.Plane → ℂ) (f g : Helmholtz.Data.Plane → ℂ) (p : Helmholtz.Data.Plane × Helmholtz.Data.Plane) : ℂ :=
  f p.1 * (G p.1 p.2 * g p.2)

/-- Reciprocity of the bilinear Green pairing, including finiteness of
both iterated expressions. No conjugation is introduced here. -/
theorem green_reciprocity (G : Helmholtz.Data.Plane → Helmholtz.Data.Plane → ℂ)
    (sym : ∀ x y, G x y = G y x) (f g v w : Helmholtz.Data.Plane → ℂ)
    (hv : ∀ᵐ x ∂diskMeasure, v x = ∫ y, G x y * f y ∂diskMeasure)
    (hw : ∀ᵐ x ∂diskMeasure, w x = ∫ y, G x y * g y ∂diskMeasure)
    (hi : Integrable (greenProduct G f g) (diskMeasure.prod diskMeasure)) :
    Integrable (fun x => f x * w x) diskMeasure ∧
    Integrable (fun x => v x * g x) diskMeasure ∧
    (∫ x, f x * w x ∂diskMeasure) = ∫ x, v x * g x ∂diskMeasure := by
  have h₁ : (fun x => ∫ y, greenProduct G f g (x,y) ∂diskMeasure) =ᵐ[diskMeasure]
      (fun x => f x * w x) := by
    filter_upwards [hw] with x hx
    rw [hx, ← integral_const_mul] <;> rfl
  have h₂ : (fun y => ∫ x, greenProduct G f g (x,y) ∂diskMeasure) =ᵐ[diskMeasure]
      (fun y => v y * g y) := by
    filter_upwards [hv] with y hy
    rw [hy, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    change f x * (G x y * g y) = G y x * f x * g y
    rw [sym x y]
    ring
  refine ⟨hi.integral_prod_left.congr h₁, hi.integral_prod_right.congr h₂, ?_⟩
  exact (integral_congr_ae h₁).symm.trans
    ((integral_prod _ hi).symm.trans ((integral_prod_symm _ hi).trans (integral_congr_ae h₂)))

/-- Density of the source difference. -/
def changedSource (k : ℝ) (a b : Medium) (v w : ℝ → Helmholtz.Data.Plane → ℂ) (d : ℝ) :=
  source k a v d - source k b w d

/-- One absolute integrability condition on the free kernel.
The second integral needed for subtraction is imposed for each fixed
observation point. These conditions follow from local integrability
of the logarithmic singularity and boundedness of the sources. -/
structure KernelFinite (k : ℝ) (a b : Medium) (v w : ℝ → Helmholtz.Data.Plane → ℂ)
    (G : Helmholtz.Data.Plane → Helmholtz.Data.Plane → ℂ) : Prop where
  first : ∀ d, ∀ᵐ x ∂diskMeasure,
    Integrable (fun y => G x y * source k a v d y) diskMeasure
  second : ∀ d, ∀ᵐ x ∂diskMeasure,
    Integrable (fun y => G x y * source k b w d y) diskMeasure
  pair : ∀ t d, Integrable
    (greenProduct G (source k a v (t + π)) (changedSource k a b v w d))
    (diskMeasure.prod diskMeasure)

/-- L495–505. The field-difference identity is derived from the two
separate volume equations and one use of symmetry. -/
theorem bilinear_identity {k : ℝ} {a b : Medium} {v w : ℝ → Helmholtz.Data.Plane → ℂ}
    {G : Helmholtz.Data.Plane → Helmholtz.Data.Plane → ℂ} (sym : ∀ x y, G x y = G y x)
    (hv : VolumeSolution k a v G) (hw : VolumeSolution k b w G)
    (hi : KernelFinite k a b v w G) (t d : ℝ) :
    single k a v t d - single k b w t d =
      productKernel k v w (mediumDifference a b) (t,d) := by
  let f := source k a v (t + π)
  let g := changedSource k a b v w d
  have hd : ∀ᵐ x ∂diskMeasure, (v d - w d) x = ∫ y, G x y * g y ∂diskMeasure := by
    filter_upwards [hv.volumeEq d, hw.volumeEq d, hi.first d, hi.second d] with x h₁ h₂ i₁ i₂
    rw [Pi.sub_apply, h₁, h₂, ← integral_sub i₁ i₂]
    apply integral_congr_ae
    filter_upwards with y
    simp only [g, changedSource, Pi.sub_apply, mul_sub]
  obtain ⟨h₁, h₂, he⟩ := green_reciprocity G sym f g (v (t + π)) (v d - w d)
    (hv.volumeEq _) hd (hi.pair t d)
  have hmain := integrable_pair hv.solves hw.solves (t,d)
  have h : single k a v t d - single k b w t d =
      productKernel k v w (mediumDifference a b) (t,d) +
      ((∫ x, f x * (v d - w d) x ∂diskMeasure) -
       (∫ x, v (t + π) x * g x ∂diskMeasure)) := by
    unfold single productKernel
    rw [← integral_sub (single_integrable hv.solves t d) (single_integrable hw.solves t d),
      ← integral_sub h₁ h₂]
    erw [← integral_add hmain.integrable (h₁.sub h₂)]
    apply integral_congr_ae
    filter_upwards with x
    change _ = (((a.n x - b.n x : ℝ) : ℂ) * field k v (t + π) x * field k w d x) + _
    simp only [f, g, changedSource, source, field, Pi.add_apply, Pi.sub_apply,
      Complex.ofReal_sub]
    ring
  rw [he, sub_self, add_zero] at h
  exact h

theorem difference_from_volume {k : ℝ} {a b : Medium} {v w : ℝ → Helmholtz.Data.Plane → ℂ}
    {G : Helmholtz.Data.Plane → Helmholtz.Data.Plane → ℂ} (sym : ∀ x y, G x y = G y x)
    (hv : VolumeSolution k a v G) (hw : VolumeSolution k b w G)
    (hi : KernelFinite k a b v w G) (d : ℝ) :
    expansion k (v d - w d)
      (fun t => coeff k * productKernel k v w (mediumDifference a b) (t,d)) := by
  have h := subtract_expansions (hv.far d) (hw.far d)
  have he : ((fun t => coeff k * single k a v t d) - (fun t => coeff k * single k b w t d)) =
      (fun t => coeff k * productKernel k v w (mediumDifference a b) (t,d)) := by
    funext t
    rw [Pi.sub_apply, ← mul_sub, bilinear_identity sym hv hw hi]
  rw [he] at h
  exact h

#print axioms single_integrable
#print axioms green_reciprocity
#print axioms bilinear_identity
#print axioms difference_from_volume

section Measured

open Helmholtz.Scattering.MeasuredFamily

variable {M Λ : Type*} (o : Fields M Λ) (q : Trial M Λ)
  (realize : M → Medium) (F : Forward)

/-- Single-family compatibility of the PDE fields, the measured
kernel, and the two far-field patterns at one wavenumber.
The last condition concerns propagation of the difference field.
No norm inequality is required in this definition. -/
def PhysicalAt (k : ℝ) : Prop :=
  ∃ v w : ℝ → Data.Plane → ℂ,
    (∀ θ, solution (realize q.n₁) k θ (v θ)) ∧
    (∀ θ, solution (realize q.n₂) k θ (w θ)) ∧
    represents k v (F (realize q.n₁) k) ∧
    represents k w (F (realize q.n₂) k) ∧
    productKernel k v w q.v =ᵐ[arcPair]
      (o.product q.n₁ q.n₂ q.v k : ℝ × ℝ → ℂ) ∧
    ∀ d, expansion k (v d - w d)
      (fun t => coeff k * productKernel k v w (mediumDifference (realize q.n₁) (realize q.n₂)) (t,d))

/-- The compatibility condition follows if each scattered wave is
given by its own volume equation with the same symmetric free kernel. -/
theorem physical_of_volume {k : ℝ} {v w : ℝ → Data.Plane → ℂ}
    {G : Data.Plane → Data.Plane → ℂ} (sym : ∀ x y, G x y = G y x)
    (hv : VolumeSolution k (realize q.n₁) v G)
    (hw : VolumeSolution k (realize q.n₂) w G)
    (hi : KernelFinite k (realize q.n₁) (realize q.n₂) v w G)
    (hp : represents k v (F (realize q.n₁) k))
    (hr : represents k w (F (realize q.n₂) k))
    (hpr : productKernel k v w q.v =ᵐ[arcPair]
      (o.product q.n₁ q.n₂ q.v k : ℝ × ℝ → ℂ)) :
    PhysicalAt o q realize F k :=
  ⟨v, w, hv.solves, hw.solves, hp, hr, hpr, difference_from_volume sym hv hw hi⟩

theorem physical_density {k : ℝ} (hk : 0 ≤ k)
    (hv : q.v = contrast (realize q.n₁) (realize q.n₂))
    (model : PhysicalAt o q realize F k) :
    dataDensity o q k = (2 / π) * mismatch F (realize q.n₁) (realize q.n₂) k ^ 2 := by
  obtain ⟨v, w, _, _, hv₁, hw₁, hrep, hfar⟩ := model
  have he : productKernel k v w (mediumDifference (realize q.n₁) (realize q.n₂)) =
      productKernel k v w q.v := by
    funext z
    rw [hv]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (difference_ae (realize q.n₁) (realize q.n₂))] with x hx
    simp only [integrand, hx]
  rw [← he] at hrep
  exact data_identity hk (P := o.product q.n₁ q.n₂ q.v k)
    (difference_in_Lp hv₁ hw₁ _ hrep hfar)

/-- The actual measured band in (dv), L1103–1109. -/
theorem physical_band (hh : 0 < q.h)
    (hv : q.v = contrast (realize q.n₁) (realize q.n₂))
    (model : ∀ k ∈ Icc (o.a / q.h) (o.b / q.h), PhysicalAt o q realize F k)
    (hi : IntegrableOn (fun k => mismatch F (realize q.n₁) (realize q.n₂) k ^ 2)
      (Icc (o.a / q.h) (o.b / q.h))) :
    IntegrableOn (dataDensity o q) (Icc (o.a / q.h) (o.b / q.h)) ∧
    dataNorm o q ^ 2 = (2 / π) * q.h *
      ∫ k in Icc (o.a / q.h) (o.b / q.h), mismatch F (realize q.n₁) (realize q.n₂) k ^ 2 := by
  let e := mismatch F (realize q.n₁) (realize q.n₂)
  let I := Icc (o.a / q.h) (o.b / q.h)
  have h₀ : dataDensity o q =ᵐ[volume.restrict I] (fun k => (2 / π) * e k ^ 2) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with k hk
    exact physical_density o q realize F ((div_pos o.ha hh).le.trans hk.1) hv (model k hk)
  refine ⟨(hi.integrable.const_mul (2 / π)).congr h₀.symm, ?_⟩
  have he : (∫ k in I, dataDensity o q k) = (2 / π) * ∫ k in I, e k ^ 2 := by
    rw [← integral_const_mul]
    exact integral_congr_ae h₀
  have hn : 0 ≤ ∫ k in I, e k ^ 2 := by
    apply integral_nonneg
    intro k
    exact sq_nonneg _
  change (Real.sqrt (q.h * ∫ k in I, dataDensity o q k)) ^ 2 =
    (2 / π) * q.h * ∫ k in I, e k ^ 2
  rw [he, Real.sq_sqrt (by positivity)]
  ring

#print axioms physical_of_volume
#print axioms physical_density
#print axioms physical_band

end Measured

#print axioms direction_inner
#print axioms antipodal
#print axioms incident_correlation
#print axioms free_correlation
#print axioms subtract_expansions
#print axioms coeff_sq
#print axioms difference_in_Lp
#print axioms data_identity
#print axioms integrable_pair

end Helmholtz.ScatteringPhysical
end
