import InxRank

/-!
TeX 1444–1454. Actual synthesis between complex L² spaces with measure
R dθ on the source circle. Construct the adjoint row map first, so no
point evaluation is applied to an arbitrary L² class.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration
open Helmholtz.Instability.FirstBorn.Kernels

abbrev CircleSpace (R : ℝ) := Lp ℂ 2 (radiusArc R)

variable {ν : Measure Plane} [IsFiniteMeasure ν]

def Wcol (k : ℝ) (S : EndField ν) (p : ℝ → Field ν) (t : ℝ) :=
  (Real.sqrt k : ℂ) • (p t + S (p t))

theorem Wcol_cont (k : ℝ) (S : EndField ν) {p : ℝ → Field ν} (hp : Continuous p) :
    Continuous (Wcol k S p) := by
  unfold Wcol
  fun_prop

theorem norm_test {k : ℝ} (hk : 0 < k) (S : EndField ν) (p : ℝ → Field ν)
    (x : Field ν) (t : ℝ) :
    ‖inner ℂ (Wcol k S p t) x‖^2 = k * ‖row S (barField x) (p t)‖^2 := by
  have he : ‖inner ℂ (p t + S (p t)) x‖ = ‖row S (barField x) (p t)‖ := by
    rw [row_apply,← couple_swap_bar,couple,bar_involution]
  rw [Wcol,inner_smul_left,Complex.conj_ofReal,norm_mul,he,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hk.le]

theorem row_measure {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    (S : EndField ν) (p : ℝ → Field ν) (x : Field ν) :
    (∫ t, ‖inner ℂ (Wcol k S p t) x‖^2 ∂radiusArc R) =
      R * (k * rowPower S (barField x) p) := by
  simp_rw [norm_test hk]
  rw [radiusArc,integral_smul_measure,ENNReal.toReal_ofReal hR.le,
    smul_eq_mul,integral_const_mul]
  rfl

theorem test_mem {R : ℝ} {w : ℝ → Field ν} (hw : Continuous w) (x : Field ν) :
    MemLp (fun t ↦ inner ℂ (w t) x) 2 (radiusArc R) := by
  have hc : Continuous (fun t ↦ inner ℂ (w t) x) := hw.inner continuous_const
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ?_
  have hi : Integrable (fun t ↦ ‖inner ℂ (w t) x‖^2) arc :=
    ((hc.norm.pow 2).integrableOn_Icc (a := 0) (b := 2*π)).mono_set Ioc_subset_Icc_self
  exact hi.smul_measure ENNReal.ofReal_ne_top

def tested (R : ℝ) {w : ℝ → Field ν} (hw : Continuous w) (x : Field ν) :
    CircleSpace R := (test_mem (R := R) hw x).toLp _

theorem tested_ae (R : ℝ) {w : ℝ → Field ν} (hw : Continuous w) (x : Field ν) :
    ∀ᵐ t ∂radiusArc R, tested R hw x t = inner ℂ (w t) x :=
  (test_mem (R := R) hw x).coeFn_toLp

theorem tested_sq (R : ℝ) {w : ℝ → Field ν} (hw : Continuous w) (x : Field ν) :
    ‖tested R hw x‖^2 = ∫ t, ‖inner ℂ (w t) x‖^2 ∂radiusArc R := by
  have hc : Continuous (fun t ↦ inner ℂ (w t) x) := hw.inner continuous_const
  have hi := (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mp
    (test_mem (R := R) hw x)
  have hi' : ((∫ t, ‖inner ℂ (w t) x‖^2 ∂radiusArc R : ℝ) : ℂ) =
      ∫ t, ((‖inner ℂ (w t) x‖^2 : ℝ) : ℂ) ∂radiusArc R := by
    first
    | exact (Complex.ofRealCLM.integral_comp_comm hi).symm
    | exact Complex.ofRealCLM.integral_comp_comm hi
  apply Complex.ofReal_injective
  rw [hi']
  have he : ((‖tested R hw x‖^2:ℝ):ℂ) =
      inner ℂ (tested R hw x) (tested R hw x) := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  rw [he,MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [tested_ae R hw x] with t ht
  rw [ht,complex_pair,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

def testLinear (R : ℝ) {w : ℝ → Field ν} (hw : Continuous w) :
    Field ν →ₗ[ℂ] CircleSpace R where
  toFun := tested R hw
  map_add' := by
    intro x y
    apply Lp.ext
    filter_upwards [tested_ae R hw (x+y),tested_ae R hw x,tested_ae R hw y,
      Lp.coeFn_add (tested R hw x) (tested R hw y)] with t h₀ hx hy ha
    rw [h₀,ha,Pi.add_apply,hx,hy,inner_add_right]
  map_smul' := by
    intro c x
    apply Lp.ext
    filter_upwards [tested_ae R hw (c • x),tested_ae R hw x,
      Lp.coeFn_smul c (tested R hw x)] with t h₀ hx hs
    change tested R hw (c • x) t = (c • tested R hw x) t
    rw [h₀,hs,Pi.smul_apply,smul_eq_mul,hx,inner_smul_right]

def Synthesizes (R : ℝ) (w : ℝ → Field ν) (W : CircleSpace R →L[ℂ] Field ν) : Prop :=
  ∀ (x : Field ν) (f : CircleSpace R),
    inner ℂ x (W f) = ∫ t, inner ℂ x (w t) * f t ∂radiusArc R

theorem build_synthesis {R C : ℝ} (hc : 0 ≤ C)
    {w : ℝ → Field ν} (hw : Continuous w)
    (hb : ∀ x : Field ν, ‖tested R hw x‖ ≤ C * ‖x‖) :
    ∃ W : CircleSpace R →L[ℂ] Field ν, Synthesizes R w W ∧ ‖W‖ ≤ C := by
  let A := (testLinear R hw).mkContinuous C hb
  refine ⟨ContinuousLinearMap.adjoint A,?_,?_⟩
  · intro x f
    rw [ContinuousLinearMap.adjoint_inner_right,MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [tested_ae R hw x] with t ht
    change inner ℂ (tested R hw x t) (f t) = _
    rw [ht,complex_pair,inner_conj_symm]
  · rw [ContinuousLinearMap.adjoint.norm_map]
    exact A.opNorm_le_bound hc hb

theorem adjoint_value {R : ℝ} {w : ℝ → Field ν} (hw : Continuous w)
    {W : CircleSpace R →L[ℂ] Field ν} (hs : Synthesizes R w W) (x : Field ν) :
    ∀ᵐ t ∂radiusArc R, ContinuousLinearMap.adjoint W x t = inner ℂ (w t) x := by
  have h (f : CircleSpace R) :
      inner ℂ (ContinuousLinearMap.adjoint W x) f = inner ℂ (tested R hw x) f := by
    rw [ContinuousLinearMap.adjoint_inner_left,hs,MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [tested_ae R hw x] with t ht
    rw [ht,complex_pair,inner_conj_symm]
  have he : ContinuousLinearMap.adjoint W x = tested R hw x := by
    let y := ContinuousLinearMap.adjoint W x - tested R hw x
    have h₀ : inner ℂ y y = 0 := by
      change inner ℂ (ContinuousLinearMap.adjoint W x - tested R hw x) y = _
      rw [inner_sub_left,h,sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h₀)
  rw [he]
  exact tested_ae R hw x

def sandwiched {R : ℝ} (W₁ : CircleSpace R →L[ℂ] Field ν) (M : EndField ν)
    (W₂ : CircleSpace R →L[ℂ] Field ν) :=
  (ContinuousLinearMap.adjoint W₁).comp (M.comp W₂)

def IsBoundaryKernel {R : ℝ} (H : CircleSpace R →L[ℂ] CircleSpace R)
    (K : ℝ → ℝ → ℂ) : Prop :=
  ∀ f : CircleSpace R, ∀ᵐ β ∂radiusArc R,
    H f β = ∫ α, K β α * f α ∂radiusArc R

theorem star_representation {R k : ℝ} {S T : EndField ν}
    {p : ℝ → Field ν} (hp : Continuous p)
    {W₁ W₂ : CircleSpace R →L[ℂ] Field ν}
    (h₁ : Synthesizes R (Wcol k S p) W₁) (h₂ : Synthesizes R (Wcol k T p) W₂)
    (M : EndField ν) :
    IsBoundaryKernel (sandwiched W₁ M W₂) (starKernel k M S T p) := by
  intro f
  filter_upwards [adjoint_value (Wcol_cont k S hp) h₁ (M (W₂ f))] with t ht
  change ContinuousLinearMap.adjoint W₁ (M (W₂ f)) t = _
  rw [ht,← ContinuousLinearMap.adjoint_inner_left,h₂]
  refine integral_congr_ae ?_
  filter_upwards with α
  rw [ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem synthesis_uniform {H : Profile} (d : Relations H) (h : Nicholson H)
    (hRe : ∀ t : ℝ, 0 < t → (H 0 t).re = (bessel 0 t).re)
    {R k₀ C₀ M : ℝ} (hb : 1 < R) (hk₀ : 0 < k₀) (hc : 0 ≤ C₀) (hm : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℝ) (h₀ : k₀ ≤ k), InteriorGraf H k R →
      ∀ (a : Field unitDisk) (G U S : EndField unitDisk),
      FreeGreen H k G → Multiplies a U → barField a = a →
      VolumeEquation k G U S → ‖U‖ ≤ M → ‖full G S‖ ≤ C₀/k →
      let p := source d h (inv_lt_one_of_one_lt₀ hb) (hk₀.trans_le h₀)
        (zero_lt_one.trans hb) (full_geometry hb)
      ∃ W : CircleSpace R →L[ℂ] Field unitDisk,
        Synthesizes R (Wcol k S p) W ∧ ‖W‖ ≤ C / Real.sqrt k := by
  have hR := zero_lt_one.trans hb
  have hq := (inv_pos.mpr hR).le
  have h₁ := inv_lt_one_of_one_lt₀ hb
  obtain ⟨L,hL,hpower⟩ := rank_point (C := C₀) (X := 1+C₀*M) d h hq h₁ hR hk₀
    unitDisk (full_geometry hb)
  refine ⟨Real.sqrt L,by positivity,?_⟩
  intro k h₀ hg a G U S hG hu ha hs hU hC
  have hk := hk₀.trans_le h₀
  have hr := kernel_reciprocal d h hk hG
  have ht := total_budget hk hc hm hr (symmetric_multiplier hu) hs hU hC
  rw [pow_one] at ht
  let p := source d h h₁ hk hR (full_geometry hb)
  have hp : Continuous p := (expanded_source d h hq h₁ hk hR (full_geometry hb) hg).1
  refine build_synthesis (by positivity) (Wcol_cont k S hp) ?_
  intro x
  have he := hpower k h₀ hg a G U S hr (unit_flux d h hRe hk hG) hu ha hs hC ht (barField x)
  rw [bar_norm] at he
  have hm' : ‖tested R (Wcol_cont k S hp) x‖^2 ≤ L/k * ‖x‖^2 := by
    rw [tested_sq,row_measure hk hR,div_mul_eq_mul_div,le_div_iff₀ hk]
    exact (le_of_eq (by ring)).trans he
  have hw := Real.sqrt_le_sqrt hm'
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_div hL.le] at hw
  exact hw

#print axioms Wcol_cont
#print axioms norm_test
#print axioms row_measure
#print axioms test_mem
#print axioms tested_ae
#print axioms tested_sq
#print axioms build_synthesis
#print axioms adjoint_value
#print axioms star_representation
#print axioms synthesis_uniform

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
