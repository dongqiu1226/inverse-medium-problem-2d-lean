import FinishB2Xray

/-!
Class C, main.tex 1629–1635, Lemma 5.5. The disk space uses Lebesgue area on the
open unit disk. The zero extension, its Fourier norm, and the optical
line integral are defined here on that very space. We also allow complex
contrasts. The real theorem in FinishB2Xray supplies both components with
one constant and one family of incoming coordinates.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms.Disk
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.Simple.Upper.Incoming.Boundary
  (Collar collar_exists JacobiSignFormula PolarJacobiFormula SantaloIdentity)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (LinearPeano)
open MeasureTheory Set Metric Filter FourierTransform
open scoped Topology ContDiff
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

abbrev Sample := Lp ℂ 2 (diskArea 1)

def extendFn (f : Plane → ℂ) := (ball (0 : Plane) 1).indicator f

theorem extend_mem (v : Sample) : MemLp (extendFn v) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_ball).mpr (Lp.memLp v)

def extend (v : Sample) : State := (extend_mem v).toLp _

/-- Changing the disk representative leaves its extension unchanged a.e. -/
theorem extend_ae {v : Sample} {f : Plane → ℂ} (he : f =ᵐ[diskArea 1] ⇑v) :
    extendFn f =ᵐ[volume] ⇑(extend v) := by
  refine EventuallyEq.trans ?_ (extend_mem v).coeFn_toLp.symm
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp he] with x hx
  by_cases h : x ∈ ball (0 : Plane) 1
  · simp only [extendFn,indicator_of_mem h,hx h]
  simp only [extendFn,indicator_of_notMem h]

def realPart (v : Sample) : Contrast := Complex.reCLM.compLp (extend v)
def imagPart (v : Sample) : Contrast := Complex.imCLM.compLp (extend v)

theorem components {v : Sample} {f : Plane → ℂ} (he : f =ᵐ[diskArea 1] ⇑v) :
    (fun x => (extendFn f x).re) =ᵐ[volume] ⇑(realPart v) ∧
    (fun x => (extendFn f x).im) =ᵐ[volume] ⇑(imagPart v) := by
  constructor
  · filter_upwards [extend_ae he,Complex.reCLM.coeFn_compLp (extend v)] with x hx hr
    exact (congrArg Complex.re hx).trans hr.symm
  filter_upwards [extend_ae he,Complex.imCLM.coeFn_compLp (extend v)] with x hx hi
  exact (congrArg Complex.im hx).trans hi.symm

theorem supported (v : Sample) : Supported (realPart v) ∧ Supported (imagPart v) := by
  obtain ⟨ha,hb⟩ := components (v:=v) (f:=⇑v) EventuallyEq.rfl
  have hz (x : Plane) (hx : 1 ≤ ‖x‖) : extendFn v x = 0 :=
    indicator_of_notMem (by simpa [mem_ball] using hx : x ∉ ball (0 : Plane) 1) _
  constructor
  · filter_upwards [ha] with x hx
    intro h
    rw [← hx,hz x h,Complex.zero_re]
  filter_upwards [hb] with x hx
  intro h
  rw [← hx,hz x h,Complex.zero_im]

section Assembly
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def join (a b : Lp ℝ 2 μ) : Lp ℂ 2 μ :=
  Complex.ofRealCLM.compLp a + Complex.I • Complex.ofRealCLM.compLp b

theorem join_ae (a b : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, join a b x = (a x : ℂ) + (b x : ℂ)*Complex.I := by
  let u := Complex.ofRealCLM.compLp a
  let w := Complex.ofRealCLM.compLp b
  filter_upwards [Lp.coeFn_add u (Complex.I • w),Lp.coeFn_smul Complex.I w,
    Complex.ofRealCLM.coeFn_compLp a,Complex.ofRealCLM.coeFn_compLp b] with x h₁ h₂ ha hb
  change u x = (a x : ℂ) at ha
  change w x = (b x : ℂ) at hb
  change (u + Complex.I • w) x = _
  rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,smul_eq_mul,ha,hb,mul_comm Complex.I]

private theorem projection_le {a : Lp ℝ 2 μ} {z : Lp ℂ 2 μ}
    (he : ∀ᵐ x ∂μ, ‖a x‖ ≤ ‖z x‖) : ‖a‖ ≤ ‖z‖ := by
  have ha : ‖a‖^2 = ∫ x, ‖a x‖^2 ∂μ := by
    simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜:=ℝ) a a
  have hz : ‖z‖^2 = ∫ x, ‖z x‖^2 ∂μ := by
    simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜:=ℝ) z z
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [ha,hz]
  refine integral_mono_ae (Lp.memLp a).norm.integrable_sq (Lp.memLp z).norm.integrable_sq ?_
  filter_upwards [he] with x hx
  exact pow_le_pow_left₀ (norm_nonneg _) hx _

theorem join_bound (a b : Lp ℝ 2 μ) : ‖a‖ ≤ ‖join a b‖ ∧ ‖b‖ ≤ ‖join a b‖ := by
  constructor
  · apply projection_le
    filter_upwards [join_ae a b] with x hx
    have h := Complex.abs_re_le_norm (join a b x)
    simpa [hx,Real.norm_eq_abs] using h
  apply projection_le
  filter_upwards [join_ae a b] with x hx
  have h := Complex.abs_im_le_norm (join a b x)
  simpa [hx,Real.norm_eq_abs] using h

end Assembly

theorem extend_join (v : Sample) : extend v = join (realPart v) (imagPart v) := by
  apply Lp.ext
  filter_upwards [join_ae (realPart v) (imagPart v),Complex.reCLM.coeFn_compLp (extend v),
    Complex.imCLM.coeFn_compLp (extend v)] with x hx hr hi
  change realPart v x = (extend v x).re at hr
  change imagPart v x = (extend v x).im at hi
  rw [hx,hr,hi,Complex.re_add_im]

def density (u : State) (ξ : Plane) : ℝ := ‖(𝓕 u : State) ξ‖^2 / weight ξ

def sobolev (v : Sample) : ℝ := Real.sqrt (∫ ξ, density (extend v) ξ)

/-- Fourier density of a complex contrast, using the same 2π convention
as halfDensity. This also proves absolute integrability of the density. -/
theorem density_ae (v : Sample) :
    let w := half (realPart v) + Complex.I • half (imagPart v)
    density (extend v) =ᵐ[volume] (fun ξ => ‖w ξ‖^2) := by
  let a := realPart v
  let b := imagPart v
  have hF : (𝓕 (extend v) : State) = freq a + Complex.I • freq b := by
    simp only [extend_join,join,FourierTransform.fourier_add,FourierTransform.fourier_smul,
      a,b,freq]
  filter_upwards [half_ae a,half_ae b,Lp.coeFn_add (half a) (Complex.I • half b),
    Lp.coeFn_smul Complex.I (half b),Lp.coeFn_add (freq a) (Complex.I • freq b),
    Lp.coeFn_smul Complex.I (freq b)] with ξ ha hb h₁ h₂ h₃ h₄
  have he : (half a + Complex.I • half b) ξ =
      (Real.sqrt (weight ξ))⁻¹ • (𝓕 (extend v) : State) ξ := by
    rw [hF,h₁,Pi.add_apply,h₂,Pi.smul_apply,h₃,Pi.add_apply,h₄,Pi.smul_apply,ha,hb,
      divide,divide,smul_add]
    rw [smul_comm Complex.I (Real.sqrt (weight ξ))⁻¹ (freq b ξ)]
  change density (extend v) ξ = ‖(half a + Complex.I • half b) ξ‖^2
  rw [he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
    Real.sq_sqrt (zero_le_one.trans (weight_one ξ)),density,div_eq_mul_inv,mul_comm]

theorem sobolev_bound (v : Sample) :
    Integrable (density (extend v)) ∧
    sobolev v ≤ negativeHalf (realPart v) + negativeHalf (imagPart v) := by
  let a := half (realPart v)
  let b := half (imagPart v)
  let w := a + Complex.I • b
  have hw : density (extend v) =ᵐ[volume] (fun ξ => ‖w ξ‖^2) := density_ae v
  refine ⟨(Lp.memLp w).norm.integrable_sq.congr hw.symm,?_⟩
  have he : sobolev v = ‖w‖ := by
    rw [sobolev,integral_congr_ae hw,← energy,Real.sqrt_sq (norm_nonneg _)]
  rw [he,← half_norm,← half_norm]
  exact (norm_add_le a (Complex.I • b)).trans_eq (by rw [norm_smul,Complex.norm_I,one_mul])

variable {S : Set Medium} {b : ℝ}

def transform (b : ℝ) (n : Medium) (v : Sample) : Lp ℂ 2 (incomingMeasure b) :=
  join (actualTransform b n (realPart v)) (actualTransform b n (imagPart v))

def integrand (b : ℝ) (n : Medium) (f : Plane → ℂ) (q : ℝ × ℝ) (t : ℝ) :=
  let x := (actualFlow b n q t).1
  extendFn f x / (n.n x : ℂ)

theorem representation
    (h : RayInput S b (actualFlow b) (actualExit b) (actualTransform b))
    {n : Medium} (hn : n ∈ S) (v : Sample) {f : Plane → ℂ}
    (hm : Measurable f) (he : f =ᵐ[diskArea 1] ⇑v) :
    ∀ᵐ q ∂incomingMeasure b,
      IntegrableOn (integrand b n f q) (Icc 0 (actualExit b n q)) ∧
      transform b n v q = ∫ t in Icc 0 (actualExit b n q), integrand b n f q t := by
  obtain ⟨hs,ht⟩ := supported v
  obtain ⟨ha,hb⟩ := components he
  have hz : Measurable (extendFn f) := hm.indicator measurableSet_ball
  have hr := h.2.2.1 n hn _ hs _ (Complex.continuous_re.measurable.comp hz) ha
  have hi := h.2.2.1 n hn _ ht _ (Complex.continuous_im.measurable.comp hz) hb
  filter_upwards [hr,hi,join_ae (actualTransform b n (realPart v))
    (actualTransform b n (imagPart v))] with q h₁ h₂ hj
  let x := fun t => (actualFlow b n q t).1
  let u := fun t => (extendFn f (x t)).re / n.n (x t)
  let w := fun t => (extendFn f (x t)).im / n.n (x t)
  let T := Icc 0 (actualExit b n q)
  have hu : Integrable u (volume.restrict T) := h₁.1
  have hw : Integrable w (volume.restrict T) := h₂.1
  have hiu : Integrable (fun t => (u t : ℂ)) (volume.restrict T) := hu.ofReal
  have hiw : Integrable (fun t => (w t : ℂ)*Complex.I) (volume.restrict T) :=
    hw.ofReal.mul_const _
  have eq : integrand b n f q = fun t => (u t : ℂ) + (w t : ℂ)*Complex.I := by
    funext t
    let z := extendFn f (x t)
    change z / (n.n (x t) : ℂ) = ((z.re / n.n (x t) : ℝ) : ℂ) +
      ((z.im / n.n (x t) : ℝ) : ℂ)*Complex.I
    rw [Complex.ofReal_div,Complex.ofReal_div,div_mul_eq_mul_div,← add_div,Complex.re_add_im]
  rw [eq]
  refine ⟨hiu.add hiw,?_⟩
  rw [transform,hj,h₁.2,h₂.2,integral_add hiu hiw,integral_mul_const,
    integral_complex_ofReal,integral_complex_ofReal] <;> rfl

def Estimate (S : Set Medium) (b : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ n ∈ S, ∀ v : Sample,
    Integrable (density (extend v)) ∧ sobolev v ≤ C * ‖transform b n v‖ ∧
    ∀ f : Plane → ℂ, Measurable f → f =ᵐ[diskArea 1] ⇑v →
      ∀ᵐ q ∂incomingMeasure b,
        IntegrableOn (integrand b n f q) (Icc 0 (actualExit b n q)) ∧
        transform b n v q = ∫ t in Icc 0 (actualExit b n q), integrand b n f q t

theorem estimate_of_input
    (h : RayInput S b (actualFlow b) (actualExit b) (actualTransform b)) :
    Estimate S b := by
  obtain ⟨C,hC,hu⟩ := h.2.2.2
  refine ⟨2*C,by positivity,?_⟩
  intro n hn v
  obtain ⟨hs,ht⟩ := supported v
  obtain ⟨hi,hv⟩ := sobolev_bound v
  obtain ⟨ha,hb⟩ := join_bound (actualTransform b n (realPart v))
    (actualTransform b n (imagPart v))
  refine ⟨hi,?_,fun _ hm he => representation h hn v hm he⟩
  have h₁ := (hu n hn _ hs).trans (mul_le_mul_of_nonneg_left ha hC.le)
  have h₂ := (hu n hn _ ht).trans (mul_le_mul_of_nonneg_left hb hC.le)
  exact hv.trans ((add_le_add h₁ h₂).trans_eq (by unfold transform;ring))

/-- The two families need not be nested. Their real and imaginary parts
are both estimated on the same measurement space. -/
theorem Estimate.union {U : Set Medium} (h : Estimate S b) (h' : Estimate U b) :
    Estimate (S ∪ U) b := by
  obtain ⟨C,hC,hS⟩ := h
  obtain ⟨D,hD,hU⟩ := h'
  refine ⟨max C D,hC.trans_le (le_max_left _ _),?_⟩
  intro n hn v
  rcases hn with hs | hu
  · obtain ⟨hi,hb,he⟩ := hS n hs v
    exact ⟨hi,hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),he⟩
  obtain ⟨hi,hb,he⟩ := hU n hu v
  exact ⟨hi,hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),he⟩

theorem lemma_5_5_disk_at_collar (hp : LinearPeano) (hj : JacobiSignFormula)
    (hf : PolarJacobiFormula) (ht : SantaloIdentity)
    {γ : ℝ} {hs : SimpleFamily S} (d : Collar hs γ) (hne : S.Nonempty) :
    Estimate S (1+γ) :=
  estimate_of_input (ray_input_on_collar hp hj hf ht d hne)

theorem lemma_5_5_disk (hp : LinearPeano) (hj : JacobiSignFormula)
    (hf : PolarJacobiFormula) (ht : SantaloIdentity) (hs : SimpleFamily S) :
    ∃ b : ℝ, 1 < b ∧ Estimate S b := by
  by_cases hne : S.Nonempty
  · obtain ⟨γ,d⟩ := collar_exists hs hne
    exact ⟨1+γ,lt_add_of_pos_right _ d.pos,lemma_5_5_disk_at_collar hp hj hf ht d hne⟩
  exact ⟨2,by norm_num,1,one_pos,fun n hn => (hne ⟨n,hn⟩).elim⟩

#print axioms extend_mem
#print axioms extend_ae
#print axioms components
#print axioms supported
#print axioms join_ae
#print axioms join_bound
#print axioms extend_join
#print axioms density_ae
#print axioms estimate_of_input
#print axioms Estimate.union
#print axioms representation
#print axioms sobolev_bound
#print axioms lemma_5_5_disk_at_collar
#print axioms lemma_5_5_disk
end Helmholtz.Interfaces.RayForms.Disk
end
