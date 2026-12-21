import InxBall

/-!
TeX 1457–1472. The physical free operator is built with no k²
in the kernel. The pointwise correction bound follows from the
explicit Hankel estimate and the L² total-field budget, without
requiring any separate interior regularity assumption here.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration

theorem row_exists {K : ℝ → ℂ} (hm : Measurable K) {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ r : ℝ, 0 ≤ r → ‖K r‖^2 ≤ A^2 * r⁻¹)
    (x : Plane) :
    ∃ w : Field unitDisk, ‖w‖ ≤ A*Real.sqrt diskMass ∧
      ∀ v : Field unitDisk, (∫ y, K ‖x-y‖ * v y ∂unitDisk) = inner ℂ w v := by
  obtain ⟨hi,hint⟩ := unit_inverse x
  let f (y : Plane) := conj (K ‖x-y‖)
  have hf : Measurable f := by unfold f; fun_prop
  have hw (y : Plane) : ‖f y‖^2 ≤ A^2 * ‖x-y‖⁻¹ := by
    rw [show f y = conj (K ‖x-y‖) by rfl,Complex.norm_conj]
    exact hb _ (norm_nonneg _)
  have hm₂ : MemLp f 2 unitDisk := by
    apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    refine (hi.const_mul (A^2)).mono' (hf.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hw y
  let w := hm₂.toLp f
  have he : ∀ᵐ y ∂unitDisk, w y = f y := hm₂.coeFn_toLp
  have hn : ‖w‖^2 ≤ A^2 * diskMass := by
    calc
      _ = ‖inner ℂ w w‖ := by rw [inner_self_eq_norm_sq_to_K]; simp
      _ = ‖∫ y, inner ℂ (w y) (w y) ∂unitDisk‖ := by rw [MeasureTheory.L2.inner_def]
      _ ≤ ∫ y, ‖inner ℂ (w y) (w y)‖ ∂unitDisk := norm_integral_le_integral_norm _
      _ ≤ ∫ y, A^2 * ‖x-y‖⁻¹ ∂unitDisk := by
        refine integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
          (hi.const_mul _) ?_
        filter_upwards [he] with y hy
        rw [hy]
        exact (norm_inner_le_norm _ _).trans (by simpa only [pow_two] using hw y)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hint (sq_nonneg _)
  have hr := Real.sqrt_le_sqrt hn
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha] at hr
  refine ⟨w,hr,?_⟩
  intro v
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy,RCLike.inner_apply]
  simp [f,mul_comm]

def applyDisk (K : ℝ → ℂ) (v : Field unitDisk) (x : Plane) :=
  ∫ y, K ‖x-y‖ * v y ∂unitDisk

theorem apply_measurable {K : ℝ → ℂ} (hm : Measurable K) (v : Field unitDisk) :
    Measurable (applyDisk K v) := by
  let g := (Lp.aestronglyMeasurable v).mk v
  have hg : Measurable g := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
  have ht : (fun y => v y) =ᵐ[unitDisk] g := (Lp.aestronglyMeasurable v).ae_eq_mk
  have he : applyDisk K v = fun x => ∫ y, K ‖x-y‖ * g y ∂unitDisk := by
    funext x
    apply integral_congr_ae
    filter_upwards [ht] with y hy
    rw [hy]
  rw [he]
  have h : Measurable (fun z : Plane × Plane => K ‖z.1-z.2‖ * g z.2) := by fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem radial_operator {K : ℝ → ℂ} (hm : Measurable K) {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ r : ℝ, 0 ≤ r → ‖K r‖^2 ≤ A^2 * r⁻¹) :
    ∃ G : EndField unitDisk, (∀ v, ∀ᵐ x ∂unitDisk, G v x = applyDisk K v x) ∧
      ‖G‖ ≤ Real.sqrt (area unitDisk) * (A*Real.sqrt diskMass) := by
  have hpoint (v : Field unitDisk) : ∀ᵐ x ∂unitDisk, ‖applyDisk K v x‖ ≤ A*Real.sqrt diskMass*‖v‖ := by
    filter_upwards with x
    obtain ⟨w,hw,he⟩ := row_exists hm ha hb x
    rw [applyDisk,he]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  have hmem (v : Field unitDisk) : MemLp (applyDisk K v) 2 unitDisk :=
    MemLp.of_bound (apply_measurable hm v).aestronglyMeasurable _ (hpoint v)
  let F (v : Field unitDisk) := (hmem v).toLp _
  have hF (v : Field unitDisk) : ∀ᵐ x ∂unitDisk, F v x = applyDisk K v x := (hmem v).coeFn_toLp
  let L : Field unitDisk →ₗ[ℂ] Field unitDisk := {
    toFun := F
    map_add' := by
      intro v w
      apply Lp.ext
      filter_upwards [hF (v+w),hF v,hF w,Lp.coeFn_add (F v) (F w)]
        with x h₀ hv hw hs
      obtain ⟨g,_,he⟩ := row_exists hm ha hb x
      simp only [h₀,hs,Pi.add_apply,hv,hw,applyDisk,he,inner_add_right]
    map_smul' := by
      intro c v
      apply Lp.ext
      filter_upwards [hF (c • v),hF v,Lp.coeFn_smul c (F v)]
        with x h₀ hv hs
      obtain ⟨g,_,he⟩ := row_exists hm ha hb x
      change F (c • v) x = (c • F v) x
      simp only [h₀,hs,Pi.smul_apply,hv,applyDisk,he,inner_smul_right,smul_eq_mul] }
  let C := Real.sqrt (area unitDisk) * (A * Real.sqrt diskMass)
  have hC : 0 ≤ C := by unfold C; positivity
  have hbound (v : Field unitDisk) : ‖L v‖ ≤ C*‖v‖ := by
    have hv : ∀ᵐ x ∂unitDisk, ‖F v x‖^2 ≤ (A*Real.sqrt diskMass*‖v‖)^2 := by
      filter_upwards [hF v,hpoint v] with x hx h
      rw [hx]
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    have h := Real.sqrt_le_sqrt (norm_sq_bound hv)
    rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul area_nonneg,
      Real.sqrt_sq (by positivity),← mul_assoc] at h
    exact h
  refine ⟨L.mkContinuous C hbound,hF,?_⟩
  exact (L.mkContinuous C hbound).opNorm_le_bound hC hbound

theorem unit_free {H : Profile} (d : Relations H) (h : Nicholson H)
    {k : ℝ} (hk : 0 < k) : ∃ G : EndField unitDisk, FreeGreen H k G := by
  have h₀ : 0 ≤ strength k := by unfold strength; positivity
  obtain ⟨T,ht,_⟩ := radial_operator (green_measurable d k) h₀
    (fun r hr => green_bound h hk hr)
  let c := (k:ℂ)^2
  have hc : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast hk.ne')
  refine ⟨c⁻¹ • T,?_⟩
  intro u
  filter_upwards [ht u,Lp.coeFn_smul c⁻¹ (T u)] with x hx he
  change c * (c⁻¹ • T u) x = applyDisk (green H k) u x
  rw [he,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hc,hx]

theorem couple_ext {ν : Measure Plane} [IsFiniteMeasure ν] {u v : Field ν}
    (h : ∀ x, couple x u = couple x v) : u = v := by
  have he : inner ℂ (u-v) (u-v) = 0 := by
    have hh := h (barField (u-v))
    unfold couple at hh
    rw [bar_involution] at hh
    rw [inner_sub_right,hh,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp he)

theorem correction_factor {ν : Measure Plane} [IsFiniteMeasure ν]
    {k : ℝ} {G A S : EndField ν} (hg : Reciprocal G)
    (ha : Reciprocal A) (hs : VolumeEquation k G A S) (f : Field ν) :
    S f = (k:ℂ)^2 • full G S (A f) := by
  apply couple_ext
  intro x
  have h := transpose_push hg ha hs f x
  change couple (f+S f) x = couple f (x + (k:ℂ)^2 • A (full G S x)) at h
  rw [couple_symm (f+S f),couple_add,couple_add,couple_scale,
    ha f (full G S x),couple_symm (full G S x) (A f),
    full_reciprocal hg ha hs (A f) x,couple_symm f x] at h
  rw [couple_scale]
  exact add_left_cancel h

theorem total_budget {ν : Measure Plane} [IsFiniteMeasure ν]
    {k C M : ℝ} (hk : 0 < k) (hc : 0 ≤ C) (hm : 0 ≤ M)
    {G A S : EndField ν} (hg : Reciprocal G) (ha : Reciprocal A)
    (hs : VolumeEquation k G A S) (hM : ‖A‖ ≤ M) (hC : ‖full G S‖ ≤ C/k) :
    ‖1+S‖ ≤ (1+C*M)*(1+k)^1 := by
  rw [pow_one]
  refine (1+S : EndField ν).opNorm_le_bound (by positivity) ?_
  intro f
  change ‖f+S f‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [correction_factor hg ha hs,norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hk.le]
  have h₁ := ((full G S).le_opNorm (A f)).trans
    (mul_le_mul hC ((A.le_opNorm f).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _)))
      (norm_nonneg _) (by positivity))
  calc
    _ ≤ ‖f‖ + k^2*(C/k*(M*‖f‖)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))
    _ = (1+C*M*k)*‖f‖ := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)

def regularityCost (C M : ℝ) := Real.sqrt diskMass * M * (1+C*M)

theorem regularity_nonneg {C M : ℝ} (hc : 0 ≤ C) (hm : 0 ≤ M) :
    0 ≤ regularityCost C M := by unfold regularityCost; positivity

theorem correction_uniform {H : Profile} (d : Relations H) (h : Nicholson H)
    {k C M : ℝ} (hk : 0 < k) (hc : 0 ≤ C) (hm : 0 ≤ M)
    {G A S : EndField unitDisk} (hG : FreeGreen H k G)
    (ha : Reciprocal A) (hs : VolumeEquation k G A S)
    (hM : ‖A‖ ≤ M) (hC : ‖full G S‖ ≤ C/k) :
    correctionBound S (regularityCost C M * (1+k)^3) := by
  have ht := total_budget hk hc hm (kernel_reciprocal d h hk hG) ha hs hM hC
  have hd : 0 ≤ strength k := by unfold strength; positivity
  have hdk : strength k ≤ (1+k)^2 := by
    have hv : Real.sqrt k ≤ 1+k := by nlinarith [Real.sq_sqrt hk.le]
    unfold strength
    nlinarith [mul_le_mul_of_nonneg_left hv hk.le]
  intro f
  let w := A (f+S f)
  have hw : ‖w‖ ≤ M*((1+C*M)*(1+k)*‖f‖) := by
    rw [pow_one] at ht
    exact (A.le_opNorm _).trans (mul_le_mul hM (((1+S : EndField unitDisk).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) (norm_nonneg _) hm)
  rw [hs f]
  filter_upwards [hG w,Lp.coeFn_smul ((k:ℂ)^2) (G w)] with x hx he
  obtain ⟨g,hg,hr⟩ := row_exists (green_measurable d k) hd
    (fun r hk' => green_bound h hk hk') x
  change ‖((k:ℂ)^2 • G w : Field unitDisk) x‖ ≤ _
  rw [he,Pi.smul_apply,smul_eq_mul,hx,hr]
  have hb := hg.trans (mul_le_mul_of_nonneg_right hdk (Real.sqrt_nonneg _))
  exact ((norm_inner_le_norm _ _).trans
    (mul_le_mul hb hw (norm_nonneg _) (by positivity))).trans_eq
      (by unfold regularityCost; ring)

#print axioms row_exists
#print axioms apply_measurable
#print axioms radial_operator
#print axioms unit_free
#print axioms couple_ext
#print axioms correction_factor
#print axioms total_budget
#print axioms regularity_nonneg
#print axioms correction_uniform

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
