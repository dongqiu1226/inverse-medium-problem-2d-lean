import HourBStationary

/-! main.tex 1962–1972. Hilbert–Schmidt products of spatial and arclength
kernels. The bound on a probe used for integrability need not be uniform in k. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Columns
open Helmholtz.Paper.Stationary Helmholtz.Data
open MeasureTheory Filter Set
open scoped Real ComplexConjugate
set_option maxHeartbeats 900000

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

def size (μ : Measure α) (f : α → ℂ) := Real.sqrt (∫ x, ‖f x‖^2 ∂μ)

theorem energy_id (x : Lp ℂ 2 μ) : ‖x‖^2 = ∫ t, ‖x t‖^2 ∂μ := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).mp (Lp.memLp x)
  have he : ((∫ t, ‖x t‖^2 ∂μ : ℝ) : ℂ) = ∫ t, ((‖x t‖^2 : ℝ) : ℂ) ∂μ :=
    (Complex.ofRealCLM.integral_comp_comm hi).symm
  have hn (y : ℂ) :
      ((‖y‖^2:ℝ):ℂ) = inner ℂ y y := by rw [inner_self_eq_norm_sq_to_K]; simp
  apply Complex.ofReal_injective
  rw [he]
  have hx : ((‖x‖^2:ℝ):ℂ) = inner ℂ x x := by rw [inner_self_eq_norm_sq_to_K]; simp
  rw [hx,MeasureTheory.L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ (hn (x t)).symm)

theorem energy_repr {f : α → ℂ} (h : MemLp f 2 μ) :
    ‖h.toLp f‖^2 = ∫ t, ‖f t‖^2 ∂μ := by
  rw [energy_id]
  exact integral_congr_ae (h.coeFn_toLp.mono fun _ he ↦ by dsimp only; rw [he])

theorem size_repr {f : α → ℂ} (h : MemLp f 2 μ) : size μ f = ‖h.toLp f‖ := by
  rw [size,← energy_repr h,Real.sqrt_sq (norm_nonneg _)]

theorem size_sub {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    size μ (f-g) ≤ size μ f + size μ g := by
  have he : (hf.sub hg).toLp (f-g) = hf.toLp f - hg.toLp g := by
    apply Lp.ext
    filter_upwards [(hf.sub hg).coeFn_toLp,hf.coeFn_toLp,hg.coeFn_toLp,
      Lp.coeFn_sub (hf.toLp f) (hg.toLp g)] with x h h₁ h₂ h₃
    rw [h,h₃,Pi.sub_apply,Pi.sub_apply,h₁,h₂]
  rw [size_repr (hf.sub hg),size_repr hf,size_repr hg,he]
  exact norm_sub_le _ _

theorem pairing_square {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, conj (f x)*g x ∂μ‖^2 ≤ (∫ x, ‖f x‖^2 ∂μ)*(∫ x, ‖g x‖^2 ∂μ) := by
  have he : (∫ x, conj (f x)*g x ∂μ) = inner ℂ (hf.toLp f) (hg.toLp g) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
    rw [hx,hy,mul_comm] <;> rfl
  rw [he,← energy_repr hf,← energy_repr hg,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

theorem bounded_L2 [IsFiniteMeasure μ] {f : α → ℂ} {A : ℝ}
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ A) : MemLp f 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  apply (integrable_const (A^2)).mono' (hf.norm.pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb x) _

end

def finite (P : Probe) := ∃ A : ℝ, BoundedProbe P A
def col (P : Probe) (s : ℝ) (x : Plane) := P x s
def wt (v : Scalar) (P : Probe) : Probe := fun x s ↦ (v x:ℂ)*P x s
def bilinear (μ : Space) (P Q : Probe) (q : PairY) :=
  ∫ x, conj (P x q.1)*Q x q.2 ∂μ
def hs (μ : Space) (ν : Edge) (P : Probe) :=
  Real.sqrt (∫ t, (∫ x, ‖P x t‖^2 ∂μ) ∂ν)
def cross (μ : Space) (ν : Edge) (P Q : Probe) :=
  size (ν.prod ν) (bilinear μ P Q)
def op (μ : Space) (ν : Edge) (P : Probe) (A : ℝ) :=
  ∀ f : Plane → ℂ, MemLp f 2 μ →
    (∫ s, ‖∫ x, conj (P x s)*f x ∂μ‖^2 ∂ν) ≤ A^2*(∫ x, ‖f x‖^2 ∂μ)

variable {μ : Space} {ν : Edge} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {P Q W : Probe} {v : Scalar} {A B : ℝ}

theorem finite.diff (hp : finite P) (hq : finite Q) : finite (P-Q) := by
  obtain ⟨A,hA⟩ := hp
  obtain ⟨B,hB⟩ := hq
  exact ⟨A+B,hA.1.sub hB.1,fun x t ↦
    (norm_sub_le _ _).trans (add_le_add (hA.2 x t) (hB.2 x t))⟩

theorem finite.weighted (hp : finite P) (hv : Measurable v) (hb : ∀ x, |v x| ≤ A) :
    finite (wt v P) := by
  obtain ⟨B,hB⟩ := hp
  refine ⟨A*B,((Complex.continuous_ofReal.measurable.comp hv).comp measurable_fst).mul hB.1,?_⟩
  intro x t
  rw [wt,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (hb x) (hB.2 x t) (norm_nonneg _) ((abs_nonneg _).trans (hb x))

theorem finite.column (hp : finite P) (t : ℝ) : MemLp (col P t) 2 μ := by
  obtain ⟨A,hA⟩ := hp
  exact bounded_L2 (hA.slice measurable_id measurable_const) (fun x ↦ hA.2 x t)

theorem finite.square (hp : finite P) :
    Integrable (fun t ↦ ∫ x, ‖P x t‖^2 ∂μ) ν := by
  obtain ⟨A,hA⟩ := hp
  have hm : Measurable (fun q : ℝ × Plane ↦ P q.2 q.1) :=
    hA.slice measurable_snd measurable_fst
  have hi : MemLp (fun q : ℝ × Plane ↦ P q.2 q.1) 2 (ν.prod μ) :=
    bounded_L2 hm (fun q ↦ hA.2 q.2 q.1)
  exact ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hi).integral_prod_left

theorem finite.product (hp : finite P) (hq : finite Q) (q : PairY) :
    Integrable (fun x ↦ conj (P x q.1)*Q x q.2) μ := by
  obtain ⟨A,hA⟩ := hp
  obtain ⟨B,hB⟩ := hq
  apply (integrable_const (A*B)).mono'
    ((conj_meas (hA.slice measurable_id measurable_const)).mul
      (hB.slice measurable_id measurable_const)).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.mul_apply,id_eq,norm_mul,Complex.norm_conj]
  exact mul_le_mul (hA.2 x q.1) (hB.2 x q.2) (norm_nonneg _) ((norm_nonneg _).trans (hA.2 x q.1))

theorem finite.pairs (hp : finite P) (hq : finite Q) :
    MemLp (bilinear μ P Q) 2 (ν.prod ν) := by
  obtain ⟨A,hA⟩ := hp
  obtain ⟨B,hB⟩ := hq
  have hm : Measurable (fun p : PairY × Plane ↦ conj (P p.2 p.1.1)*Q p.2 p.1.2) :=
    (conj_meas (hA.slice measurable_snd (measurable_fst.comp measurable_fst))).mul
      (hB.slice measurable_snd (measurable_snd.comp measurable_fst))
  apply bounded_L2 (A:=∫ _x : Plane, A*B ∂μ)
    hm.stronglyMeasurable.integral_prod_right'.measurable
  intro q
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (finite.product ⟨A,hA⟩ ⟨B,hB⟩ q).norm (integrable_const _)
  intro x
  simp only [Pi.mul_apply,id_eq,norm_mul,Complex.norm_conj]
  exact mul_le_mul (hA.2 x q.1) (hB.2 x q.2) (norm_nonneg _) ((norm_nonneg _).trans (hA.2 x q.1))

#print axioms pairing_square
#print axioms finite.pairs
end Helmholtz.Simple.Upper.Columns
end
