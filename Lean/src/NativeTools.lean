import DirectRows41
import CenterDisk
import WFC2FinishGPS
import WFC2NextGradient
import HourFLaplacian

-- KernelRows

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS.Cone.Source
open P1Flow
set_option maxHeartbeats 2200000
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {L : X → X → ℂ}

def powerRow (μ : Measure X) (L : X → X → ℂ) (x : X) : ℝ := ∫ y, ‖L x y‖^2 ∂μ
def applyRow (μ : Measure X) (L : X → X → ℂ) (f : Waves μ) (x : X) : ℂ := ∫ y, L x y * f y ∂μ

theorem waves_sq (f : Waves μ) : ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)

theorem power_integrable (h : MemLp (Function.uncurry L) 2 (μ.prod μ)) :
    Integrable (powerRow μ L) μ :=
  ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).integral_prod_left

theorem row_inner (h : MemLp (Function.uncurry L) 2 (μ.prod μ)) :
    ∀ᵐ x ∂μ, ∃ g : Waves μ, ‖g‖^2 = powerRow μ L x ∧ ∀ f : Waves μ,
      applyRow μ L f x = inner ℂ g f := by
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  filter_upwards [h.aestronglyMeasurable.prodMk_left,hi.prod_right_ae] with x hm hx
  have hl : MemLp (L x) 2 μ := (memLp_two_iff_integrable_sq_norm hm).mpr hx
  let g : Waves μ := hl.star.toLp (star (L x))
  have hg : (g : X → ℂ) =ᵐ[μ] star (L x) := hl.star.coeFn_toLp
  refine ⟨g,?_,?_⟩
  · rw [waves_sq,powerRow]
    apply integral_congr_ae
    filter_upwards [hg] with y hy
    simp [hy]
  intro f
  rw [applyRow,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg] with y hy
  simp [RCLike.inner_apply,hy,mul_comm]

theorem apply_bound (h : MemLp (Function.uncurry L) 2 (μ.prod μ)) (f : Waves μ) :
    ∀ᵐ x ∂μ, ‖applyRow μ L f x‖^2 ≤ powerRow μ L x * ‖f‖^2 := by
  filter_upwards [row_inner h] with x hx
  obtain ⟨g,hg,eq⟩ := hx
  rw [eq,← hg,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm g f) 2

theorem apply_mem (h : MemLp (Function.uncurry L) 2 (μ.prod μ)) (f : Waves μ) :
    MemLp (applyRow μ L f) 2 μ := by
  have hm : AEStronglyMeasurable (applyRow μ L f) μ :=
    (h.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd).integral_prod_right'
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine ((power_integrable h).mul_const (‖f‖^2)).mono' (by simp only [sq]; exact hm.norm.mul hm.norm) ?_
  filter_upwards [apply_bound h f] with x hx
  rwa [Real.norm_of_nonneg (sq_nonneg _)]

theorem kernel_action (h : MemLp (Function.uncurry L) 2 (μ.prod μ)) :
    ∃ A : Waves μ →L[ℂ] Waves μ, ∀ f : Waves μ, (A f : X → ℂ) =ᵐ[μ] applyRow μ L f := by
  let T : Waves μ →ₗ[ℂ] Waves μ := {
    toFun := fun f => (apply_mem h f).toLp _
    map_add' := by
      intro f g
      rw [← MemLp.toLp_add]
      apply MemLp.toLp_congr
      filter_upwards [row_inner h] with x hx
      obtain ⟨v,_,e⟩ := hx
      simp only [Pi.add_apply,e,inner_add_right]
    map_smul' := by
      intro c f
      rw [RingHom.id_apply,← MemLp.toLp_const_smul]
      apply MemLp.toLp_congr
      filter_upwards [row_inner h] with x hx
      obtain ⟨v,_,e⟩ := hx
      simp only [Pi.smul_apply,e,inner_smul_right,smul_eq_mul] }
  have ht (f : Waves μ) : (T f : X → ℂ) =ᵐ[μ] applyRow μ L f := (apply_mem h f).coeFn_toLp
  let C := ∫ x, powerRow μ L x ∂μ
  have hc : 0 ≤ C := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hb (f : Waves μ) : ‖T f‖ ≤ Real.sqrt C * ‖f‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [waves_sq,mul_pow,Real.sq_sqrt hc]
    unfold C
    rw [← integral_mul_const]
    apply integral_mono_ae (Lp.memLp _).norm.integrable_sq ((power_integrable h).mul_const _)
    filter_upwards [ht f,apply_bound h f] with x hx hy
    rwa [hx]
  exact ⟨T.mkContinuous _ hb,ht⟩

#print axioms row_inner
#print axioms kernel_action
end Helmholtz.Instability.P1HS.Cone.Source
end

-- KernelColumns

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS
set_option maxHeartbeats 1500000
variable {E Y ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

theorem compact_column [DecidableEq ι] (b : HilbertBasis ι ℂ E) (i : ι) (y : Y) :
    IsCompactOperator (includeHS b (lp.single 2 i y : Columns ι Y)) := by
  classical
  let φ : E →L[ℂ] ℂ := innerSL ℂ (b i)
  let g : ℂ →L[ℂ] Y := (ContinuousLinearMap.id ℂ ℂ).smulRight y
  have he : includeHS b (lp.single 2 i y : Columns ι Y) = g.comp φ := by
    apply eq_of_columns b
    intro j
    rw [column]
    change (lp.single 2 i y : Columns ι Y) j = inner ℂ (b i) (b j) • y
    by_cases h : j = i
    · subst j
      simp [inner_self_eq_norm_sq_to_K,b.orthonormal.1]
    simp [lp.single_apply,h,b.orthonormal.inner_eq_zero (Ne.symm h)]
  rw [he]
  exact (isCompactOperator_of_locallyCompactSpace_dom φ).clm_comp g

theorem compact_columns (b : HilbertBasis ι ℂ E) (v : Columns ι Y) :
    IsCompactOperator (includeHS b v) := by
  classical
  have ht := (lp.hasSum_single (by norm_num : (2:ENNReal) ≠ ⊤) v).mapL (includeHS b)
  refine isCompactOperator_of_tendsto ht (Eventually.of_forall ?_)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isCompactOperator_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (compact_column b i (v i)).add ih

#print axioms compact_columns
end Helmholtz.Instability.P1HS
end

-- KernelCompact

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProduct
namespace Helmholtz.Instability.P1HS.Cone.Source
open P1Flow
set_option maxHeartbeats 1800000
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {L : X → X → ℂ}

theorem finite_bessel (h : MemLp (Function.uncurry L) 2 (μ.prod μ))
    (A : Waves μ →L[ℂ] Waves μ) (ha : ∀ f, (A f : X → ℂ) =ᵐ[μ] applyRow μ L f)
    {ι : Type} (b : HilbertBasis ι ℂ (Waves μ)) (s : Finset ι) :
    ∑ i ∈ s, ‖A (b i)‖^2 ≤ ∫ x, powerRow μ L x ∂μ := by
  classical
  have hi (i : ι) (hi : i ∈ s) :
      Integrable (fun x => ‖A (b i) x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  rw [show (∑ i ∈ s, ‖A (b i)‖^2) =
      ∫ x, (∑ i ∈ s, ‖A (b i) x‖^2) ∂μ from by
        rw [integral_finsetSum _ hi]
        exact Finset.sum_congr rfl fun i _ => waves_sq (A (b i))]
  have hall : ∀ᵐ x ∂μ, ∀ i ∈ (s : Set ι), A (b i) x = applyRow μ L (b i) x :=
    (ae_ball_iff s.countable_toSet).mpr fun i _ => ha (b i)
  apply integral_mono_ae (integrable_finsetSum _ hi) (power_integrable h)
  filter_upwards [row_inner h,hall] with x hx he
  obtain ⟨g,hg,eq⟩ := hx
  rw [← hg]
  apply le_trans _ (b.orthonormal.sum_inner_products_le (s:=s) g)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i hi
  rw [he i hi,eq,norm_inner_symm]

theorem compact_kernel_proved : CompactKernel := by
  intro X m μ hμ L h
  obtain ⟨A,ha⟩ := kernel_action h
  refine ⟨A,?_,ha⟩
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ (Waves μ)
  have summ : Summable (fun i => ‖A (b i)‖^2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) (finite_bessel h A ha b)
  obtain ⟨v,hv,_⟩ := Helmholtz.Instability.P1HS.lift b summ.hasSum
  rw [← hv]
  exact compact_columns b v

#print axioms compact_kernel_proved
end Helmholtz.Instability.P1HS.Cone.Source
end

-- SourceTools
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff ComplexConjugate RealInnerProductSpace
open Helmholtz.Direct.Comparison Helmholtz.HourD
open Helmholtz.WaveWindow.Control 
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.Concentration (basisVec)
namespace Helmholtz.Instability.P1HS.Cone.Source.Multiplier
local notation "Pt" => Helmholtz.Data.Plane
variable {U V W Y : Pt → ℂ} {i : Fin 2} {R : ℝ} {φ : Pt → ℝ}
set_option maxHeartbeats 1200000
open Helmholtz.Concentration.Shortening.Rounding (bowl bowl_first bowl_second bowl_metric)
open Helmholtz.Concentration.Shortening (metricHessian)
open Helmholtz.Concentration.Virial (force_inner)
variable {k μ : ℝ} {x : Pt}

def quad := bowl 0 (1/2) 0
def half : Coef := fun _ => 1/2

theorem quad_smooth : ContDiff ℝ ∞ quad := by
  have hc : ContDiff ℝ ∞ (fun z : Pt => inner ℝ z z) := contDiff_id.inner ℝ contDiff_id
  simp_rw [real_inner_self_eq_norm_sq] at hc
  unfold quad bowl
  simpa only [zero_add,sub_zero] using
    (contDiff_const (c := (1/2:ℝ))).mul hc

theorem quad_first (x v : Pt) : fderiv ℝ quad x v = inner ℝ x v := by
  rw [quad,bowl_first,sub_zero]
  norm_num

theorem quad_trace (x : Pt) : traceHess quad x = 2 := by
  rw [traceHess,Fin.sum_univ_two,quad,(bowl_second _ _ _ _).fderiv]
  change 2*(1/2)*inner ℝ (basisVec 0) (basisVec 0) +
    2*(1/2)*inner ℝ (basisVec 1) (basisVec 1) = 2
  simp only [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]
  norm_num [basisVec]

theorem kinetic_flat (x v : Pt) : WaveWindow.Control.kinetic 1 quad half x v = ‖v‖^2 := by
  rw [WaveWindow.Control.kinetic,quad_trace,quad,bowl_metric,sub_zero,force_inner]
  norm_num [half,Pi.one_def,fderiv_const]
  ring

def boosted (k : ℝ) (m : Coef) (U F : Pt → ℂ) (x : Pt) :=
  F x + ((k^2*(m x-1):ℝ):ℂ) * U x

def correction (m : Coef) (x A B : Pt) (u : ℂ) :=
  (2*(m x - 1) + fderiv ℝ m x x) * ‖u‖^2 +
    2*(m x - 1)*(u.re * inner ℝ x A + u.im * inner ℝ x B)

def work (k R : ℝ) (x A B : Pt) (u F : ℂ) :=
  2 * (F.re * inner ℝ x A + F.im * inner ℝ x B) +
    (F.re * u.re + F.im * u.im) + 2*k*R*momentum u F

theorem radial_identity (m : Coef) (k R : ℝ) (U F : Pt → ℂ) (x A B : Pt) :
    signedDensity 1 quad half U (boosted k m U F) (fun _ => A) (fun _ => B) k R 1 x +
        k^2 * correction m x A B (U x) =
      ‖A‖^2 + ‖B‖^2 + (m x + fderiv ℝ m x x)*(k*‖U x‖)^2 -
        work k R x A B (U x) (F x) := by
  have hhalf (v : Pt) : fderiv ℝ half x v = 0 := by unfold half;simp
  simp only [signedDensity,density,kinetic_flat,WaveWindow.Control.potential,quad_trace]
  simp only [WaveWindow.Control.mix,WaveWindow.Control.pairing,WaveWindow.Control.drift,quad_first,correction,work,momentum,boosted,Pi.one_apply,
    hhalf,half,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_pow,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem component (hx : ‖x‖ ≤ R) (q : ℝ) (A : Pt) :
    2*q*inner ℝ x A ≤ ‖A‖^2 + R^2*q^2 := by
  have he := (abs_real_inner_le_norm x A).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg A))
  have hq : q*inner ℝ x A ≤ |q| * (R*‖A‖) :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left he (abs_nonneg q)))
  have hs := sq_nonneg (‖A‖-R*|q|)
  rw [sub_sq,mul_pow,sq_abs] at hs
  linarith only [hs,hq]

theorem weighted_dot (u F : ℂ) :
    F.re*u.re + F.im*u.im ≤ ‖F‖*‖u‖ := by
  have h := (Complex.re_le_norm (conj F*u))
  simpa only [Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,
    sub_neg_eq_add,norm_mul,Complex.norm_conj] using h

theorem weighted_current (u F : ℂ) :
    momentum u F ≤ ‖F‖*‖u‖ := by
  have h := (Complex.im_le_norm (conj F*u))
  rw [momentum]
  simpa only [Complex.mul_im,Complex.conj_re,Complex.conj_im,neg_mul,
    sub_eq_add_neg,norm_mul,Complex.norm_conj,mul_comm u.im,mul_comm u.re] using h

def cost (k μ R : ℝ) := R^2 + μ⁻¹*(R+1/(2*k))^2

theorem cross_bound (hk : 0 < k) (hμ : 0 < μ) (R u f : ℝ) :
    (1+2*k*R)*(f*u) ≤ μ/2*(k*u)^2 + 2*μ⁻¹*(R+1/(2*k))^2*f^2 := by
  let δ := R+1/(2*k)
  have hs := mul_nonneg (inv_nonneg.mpr hμ.le) (sq_nonneg (μ*k*u-2*δ*f))
  have h₁ : (1+2*k*R) = 2*k*δ := by unfold δ; field_simp; ring
  rw [h₁]
  change 2*k*δ*(f*u) ≤ μ/2*(k*u)^2 + 2*μ⁻¹*δ^2*f^2
  have he : μ⁻¹*(μ*k*u-2*δ*f)^2 =
      μ*(k*u)^2 + 4*μ⁻¹*δ^2*f^2 - 4*k*δ*(f*u) := by
    field_simp; ring
  rw [he] at hs
  linarith

theorem work_bound (hk : 0 < k) (hμ : 0 < μ) (hx : ‖x‖ ≤ R)
    (A B : Pt) (u F : ℂ) :
    work k R x A B u F ≤ ‖A‖^2 + ‖B‖^2 + μ/2*(k*‖u‖)^2 +
      2*cost k μ R*‖F‖^2 := by
  have hr : 0 ≤ R := (norm_nonneg x).trans hx
  have hm := mul_le_mul_of_nonneg_left (weighted_current u F)
    (show 0 ≤ 2*k*R by positivity)
  have he : R^2*‖F‖^2 = R^2*F.re^2 + R^2*F.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply];ring
  unfold work cost
  linarith only [hm,weighted_dot u F,component hx F.re A,component hx F.im B,he,
    cross_bound hk hμ R ‖u‖ ‖F‖,sq_nonneg (R*‖F‖)]

theorem density_point {m : Coef} {F : Pt → ℂ}
    (hk : 0 < k) (hμ : 0 < μ) (hm : μ ≤ m x + fderiv ℝ m x x)
    (hx : ‖x‖ ≤ R) (A B : Pt → Pt) :
    μ/2*k^2*‖U x‖^2 - 2*cost k μ R*‖F x‖^2 ≤
      signedDensity 1 quad half U (boosted k m U F) A B k R 1 x +
        k^2 * correction m x (A x) (B x) (U x) := by
  have h := radial_identity m k R U F x (A x) (B x)
  change _ ≤ signedDensity 1 quad half U (boosted k m U F)
    (fun _ => A x) (fun _ => B x) k R 1 x + _
  rw [h]
  linarith only [work_bound hk hμ hx (A x) (B x) (U x) (F x),
    mul_le_mul_of_nonneg_right hm (sq_nonneg (k*‖U x‖))]

#print axioms radial_identity
#print axioms density_point
end Helmholtz.Instability.P1HS.Cone.Source.Multiplier
end

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff ComplexConjugate RealInnerProductSpace
open Helmholtz.Direct.Comparison Helmholtz.HourD
open Helmholtz.WaveWindow.Control 
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.Concentration (basisVec)
namespace Helmholtz.Instability.P1HS.Cone.Source.Multiplier
local notation "Pt" => Helmholtz.Data.Plane
variable {U V W Y : Pt → ℂ} {i : Fin 2} {R : ℝ} {φ : Pt → ℝ}
set_option maxHeartbeats 1200000
open Helmholtz.Paper.SmoothRows (rawForced)
open Helmholtz.Concentration.LocalResolvent (radiates)
variable {k μ S t : ℝ} {m : Coef} {F : Pt → ℂ} {H : Radial.Profile}

def pull (t : ℝ) {E : Type} (f : Pt → E) (x : Pt) := f (t • x)
def forcing (t : ℝ) (F : Pt → ℂ) (x : Pt) := (t:ℂ)^2 * F (t • x)

theorem dilation (ht : 0 < t) (f : Pt → ℝ) :
    (∫ x, f (t • x)) = (t^2)⁻¹ * (∫ x, f x) := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure Pt) f t (hR:=ht.le)
  rwa [show Module.finrank ℝ Pt = 2 from finrank_euclideanSpace_fin,smul_eq_mul] at h

theorem force_mem (ht : 0 < t) (hf : MemLp F 2 volume) : MemLp (forcing t F) 2 volume := by
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure Pt) ht.ne'
  have hm : AEStronglyMeasurable (pull t F) volume :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving hq
  have hp : MemLp (pull t F) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hm).mpr
      ((integrable_comp_smul_iff volume (fun x => ‖F x‖^2) ht.ne').mpr hf.norm.integrable_sq)
  exact hp.const_mul _

theorem force_norm (ht : 0 < t) (F : Pt → ℂ) :
    (∫ x, ‖forcing t F x‖^2) = t^2 * (∫ x, ‖F x‖^2) := by
  simp only [forcing,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.le,mul_pow]
  rw [integral_const_mul,dilation ht (fun x => ‖F x‖^2)]
  field_simp

theorem ball_norm (ht : 0 < t) (R : ℝ) (U : Pt → ℂ) :
    (∫ x in ball (R/t), ‖pull t U x‖^2) = (t^2)⁻¹ * ∫ x in ball R, ‖U x‖^2 := by
  have he (x : Pt) : (ball (R/t)).indicator (fun y => ‖pull t U y‖^2) x =
      (ball R).indicator (fun y => ‖U y‖^2) (t • x) := by
    have hz : x ∈ ball (R/t) ↔ t • x ∈ ball R := by
      rw [mem_ball,mem_ball,norm_smul,Real.norm_of_nonneg ht.le,lt_div_iff₀ ht,mul_comm]
    by_cases hx : x ∈ ball (R/t)
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (hz.mp hx)];rfl
    · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (mt hz.mpr hx)]
  have mb (r : ℝ) : MeasurableSet (ball r) := Metric.isOpen_ball.measurableSet
  rw [← integral_indicator (mb (R/t)),← integral_indicator (mb R)]
  simp_rw [he]
  exact dilation ht _

theorem scale_solution (ht : 0 < t) (H : Radial.Profile) (k : ℝ) (F : Pt → ℂ) :
    pull t (freeField H k F) = freeField H (t*k) (forcing t F) := by
  funext x
  let f := fun y => freeKernel H k (t • x) y * F y
  have he (y : Pt) : freeKernel H (t*k) x y * forcing t F y = (t:ℂ)^2 * f (t • y) := by
    unfold f forcing freeKernel
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg ht.le,show k*(t*‖y-x‖) = t*k*‖y-x‖ by ring]
    ring
  change (∫ y, f y) = _
  rw [freeField]
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume f t (hR:=ht.le),
    show Module.finrank ℝ Pt = 2 from finrank_euclideanSpace_fin,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_pow,mul_inv_cancel_left₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht.ne'))]

theorem compact_radius (hR : 0 < R) {K : Set Pt} (hK : IsClosed K) (ht : K ⊆ ball R) :
    ∃ S : ℝ, 0 < S ∧ S < R ∧ K ⊆ Metric.closedBall (0:Pt) S := by
  have h : IsCompact K := (isCompact_closedBall (0:Pt) R).of_isClosed_subset hK
    (ht.trans Metric.ball_subset_closedBall)
  rcases K.eq_empty_or_nonempty with e|ne
  · exact ⟨R/2,half_pos hR,half_lt_self hR,by simp [e]⟩
  obtain ⟨p,hp,hmax⟩ := h.exists_isMaxOn ne continuous_norm.continuousOn
  have h₁ := mem_ball.mp (ht hp)
  obtain ⟨S,hS,hS'⟩ := exists_between h₁
  refine ⟨S,(norm_nonneg _).trans_lt hS,hS',?_⟩
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (hmax hx).trans hS.le

theorem scale_support {E L : Type} [Zero E] [Zero L]
    {f : Pt → E} {g : Pt → L} (ht : 0 < t)
    (hs : tsupport f ⊆ Metric.closedBall (0:Pt) S)
    (he : ∀ x, f (t • x) = 0 → g x = 0) :
    tsupport g ⊆ Metric.closedBall (0:Pt) (S/t) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hh : f (t • x) ≠ 0 := fun h => hx (he _ h)
  have h := hs (subset_closure (show t • x ∈ Function.support f from hh))
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.le] at h
  rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ ht,mul_comm]
  exact h

theorem scale_smooth (t : ℝ) (hc : ContDiff ℝ ∞ m) : ContDiff ℝ ∞ (pull t m) :=
  hc.comp (t • ContinuousLinearMap.id ℝ Pt).contDiff

theorem scale_radial (t : ℝ) (hc : ContDiff ℝ ∞ m)
    (hd : ∀ x, μ ≤ m x + fderiv ℝ m x x) :
    ∀ x, μ ≤ pull t m x + fderiv ℝ (pull t m) x x := by
  intro x
  let f : Pt →L[ℝ] Pt := t • ContinuousLinearMap.id ℝ Pt
  have he := ((hc.differentiable (by simp) (f x)).hasFDerivAt.comp x f.hasFDerivAt).fderiv
  change μ ≤ m (f x) + fderiv ℝ (m ∘ f) x x
  rw [he]
  exact hd (f x)

theorem scale_cost (ht : 0 < t) (hk : 0 < k) (R μ : ℝ) :
    (R/t)^2 + μ⁻¹ * (R/t + 1/(2*(t*k)))^2 =
      (t^2)⁻¹ * (R^2 + μ⁻¹ * (R + 1/(2*k))^2) := by
  have he : R/t + 1/(2*(t*k)) = (R+1/(2*k))/t := by field_simp
  rw [he,div_pow,div_pow,div_eq_mul_inv,div_eq_mul_inv]
  ring

#print axioms force_mem
#print axioms scale_solution
#print axioms compact_radius
end Helmholtz.Instability.P1HS.Cone.Source.Multiplier
end

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff ComplexConjugate RealInnerProductSpace
open Helmholtz.Direct.Comparison Helmholtz.HourD
open Helmholtz.WaveWindow.Control 
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.Concentration (basisVec)
namespace Helmholtz.Instability.P1HS.Cone.Source.Multiplier
local notation "Pt" => Helmholtz.Data.Plane
variable {U V W Y : Pt → ℂ} {i : Fin 2} {R : ℝ} {φ : Pt → ℝ}
set_option maxHeartbeats 1200000

def d (i : Fin 2) (φ : Pt → ℝ) (x : Pt) := fderiv ℝ φ x (basisVec i)
def lift (φ : Pt → ℝ) (x : Pt) : ℂ := φ x

theorem d_cont (i : Fin 2) (hφ : ContDiff ℝ ∞ φ) : Continuous (d i φ) :=
  by
    have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
    exact (hd.clm_apply contDiff_const).continuous

theorem lift_smooth (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (lift φ) :=
  Complex.ofRealCLM.contDiff.comp hφ

theorem lift_ts (φ : Pt → ℝ) : tsupport (lift φ) = tsupport φ := by
  have he : Function.support (lift φ) = Function.support φ := by
    ext x
    simp [lift,Function.mem_support]
  rw [tsupport,he,tsupport]

theorem lift_dx (i : Fin 2) (hφ : ContDiff ℝ ∞ φ) : dx i (lift φ) = lift (d i φ) := by
  funext x
  have h := (Complex.ofRealCLM.hasFDerivAt.comp x
    (hφ.differentiable (by simp) x).hasFDerivAt).fderiv
  change fderiv ℝ (Complex.ofRealCLM ∘ φ) x (basisVec i) = _
  rw [h]
  rfl

structure Jet (i : Fin 2) (U V : Pt → ℂ) : Prop where
  cont : Continuous U
  compact : HasCompactSupport U
  mem : Integrable V
  test : ∀ φ : Pt → ℝ, ContDiff ℝ ∞ φ →
    (∫ x, U x * (d i φ x:ℂ) + V x * (φ x:ℂ)) = 0

theorem Jet.star (h : Jet i U V) : Jet i (fun x => conj (U x)) (fun x => conj (V x)) := by
  refine ⟨h.cont.star,?_,Complex.conjCLE.toContinuousLinearMap.integrable_comp h.mem,?_⟩
  · exact h.compact.comp_left (show conj (0:ℂ) = 0 from map_zero _)
  intro φ hφ
  have he := congrArg conj (h.test φ hφ)
  rw [← integral_conj] at he
  simpa only [map_add,map_mul,Complex.conj_ofReal,map_zero] using he

def weighted (U : Pt → ℂ) (φ : Pt → ℝ) : Pt → ℂ := U * lift φ
def velocity (i : Fin 2) (U V : Pt → ℂ) (φ : Pt → ℝ) (x : Pt) :=
  U x * (d i φ x:ℂ) + V x * (φ x:ℂ)

theorem localized (hu : Continuous U) (hv : WeakPartial R i U V)
    (hf : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (ht : tsupport φ ⊆ ball R) :
    Jet i (weighted U φ) (velocity i U V φ) := by
  have h := lift_smooth hf
  have hh : HasCompactSupport (lift φ) := by rw [HasCompactSupport,lift_ts]; exact hs
  have hh' : tsupport (lift φ) ⊆ ball R := by rw [lift_ts]; exact ht
  refine ⟨hu.mul h.continuous,hh.mul_left,?_,?_⟩
  · have he := (hv _ ⟨h,hh,hh'⟩).1
    rw [lift_dx i hf] at he
    exact he
  intro ψ hψ
  have hh₂ : tsupport (lift φ * lift ψ) ⊆ ball R := by
    apply Subset.trans _ hh'
    apply closure_mono
    intro x hx
    by_contra h₀
    exact hx (by rw [Pi.mul_apply,show lift φ x = 0 from not_ne_iff.mp h₀,zero_mul])
  have he := (hv (lift φ * lift ψ) ⟨h.mul (lift_smooth hψ),hh.mul_right,hh₂⟩).2
  rw [dx_mul i h (lift_smooth hψ),lift_dx i hf,lift_dx i hψ] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards with x
  simp only [velocity,weighted,lift,Pi.add_apply,Pi.mul_apply]
  ring

theorem bound_compact {E : Type} [NormedAddCommGroup E] {f : Pt → E}
    (hc : Continuous f) (hs : HasCompactSupport f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x
  by_cases hx : f x = 0
  · simpa only [hx,norm_zero] using (le_max_right C 0)
  exact (hC x (subset_closure hx)).trans (le_max_left _ _)

theorem Jet.integrable (h : Jet i U V) : Integrable U :=
  h.cont.integrable_of_hasCompactSupport h.compact

theorem d_support (i : Fin 2) (hs : HasCompactSupport φ) : HasCompactSupport (d i φ) :=
  hs.fderiv_apply ℝ (basisVec i)

theorem shift_right (i : Fin 2) (hf : ContDiff ℝ ∞ φ) (x y : Pt) :
    d i (fun t => φ (t-y)) x = d i φ (x-y) := by
  have hd := (hf.differentiable (by simp) (x-y)).hasFDerivAt
  have he := hd.comp x ((hasFDerivAt_id x).sub_const y)
  change fderiv ℝ (φ ∘ fun t => id t - y) x (basisVec i) = _
  rw [he.fderiv]
  rfl

theorem shift_left (i : Fin 2) (hf : ContDiff ℝ ∞ φ) (x y : Pt) :
    d i (fun t => φ (x-t)) y = -d i φ (x-y) := by
  have hd := (hf.differentiable (by simp) (x-y)).hasFDerivAt
  have he := hd.comp y ((hasFDerivAt_id y).const_sub x)
  change fderiv ℝ (φ ∘ fun t => x - t) y (basisVec i) = _
  rw [he.fderiv]
  simp [d]

theorem mem_lift (hu : Integrable U)
    (hf : Continuous φ) (hs : HasCompactSupport φ) {f : Pt → Pt} (hc : Continuous f) :
    Integrable (fun x => U x * (φ (f x) : ℂ)) := by
  obtain ⟨M,_,hb⟩ := bound_compact hf hs
  exact hu.mul_bdd (Complex.continuous_ofReal.comp
    (hf.comp hc)).aestronglyMeasurable (Eventually.of_forall fun x => by
      simpa only [Function.comp_apply,Complex.norm_real] using hb (f x))

theorem Jet.right (h : Jet i U V) (hf : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (y : Pt) :
    (∫ x, V x * (φ (x-y):ℂ)) = -(∫ x, U x * (d i φ (x-y):ℂ)) := by
  have hc : Continuous (fun x : Pt => x-y) := continuous_id.sub continuous_const
  have he := h.test (fun x => φ (x-y)) (hf.comp (contDiff_id.sub contDiff_const))
  simp_rw [shift_right i hf] at he
  rw [integral_add (mem_lift h.integrable (d_cont i hf) (d_support _ hs) hc)
    (mem_lift h.mem hf.continuous hs hc)] at he
  exact eq_neg_of_add_eq_zero_right he

theorem Jet.left (h : Jet i U V) (hf : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (x : Pt) :
    (∫ y, V y * (φ (x-y):ℂ)) = (∫ y, U y * (d i φ (x-y):ℂ)) := by
  have hc : Continuous (fun y : Pt => x-y) := continuous_const.sub continuous_id
  have he := h.test (fun y => φ (x-y)) (hf.comp (contDiff_const.sub contDiff_id))
  simp_rw [shift_left i hf,Complex.ofReal_neg,mul_neg] at he
  have hi : Integrable (fun y => -(U y * (d i φ (x-y):ℂ))) :=
    (mem_lift h.integrable (d_cont i hf) (d_support _ hs) hc).neg
  rw [integral_add hi
    (mem_lift h.mem hf.continuous hs hc)] at he
  rw [integral_neg] at he
  linear_combination he

def convolution (φ : Pt → ℝ) (U : Pt → ℂ) (x : Pt) :=
  ∫ y, U y * (φ (x-y):ℂ)

def bracket (V : Pt → ℂ) (φ : Pt → ℝ) (U : Pt → ℂ) :=
  ∫ x, V x * convolution φ U x

theorem switch (hu : Integrable U) (hv : Integrable V)
    (hf : Continuous φ) (hs : HasCompactSupport φ) :
    bracket V φ U = ∫ y, U y * (∫ x, V x * (φ (x-y):ℂ)) := by
  obtain ⟨M,_,hb⟩ := bound_compact hf hs
  have hc : Continuous (fun p : Pt × Pt => (φ (p.1-p.2):ℂ)) :=
    Complex.continuous_ofReal.comp (hf.comp (continuous_fst.sub continuous_snd))
  have hi : Integrable (fun p : Pt × Pt => V p.1 * U p.2 * (φ (p.1-p.2):ℂ))
      (volume.prod volume) :=
    (hv.mul_prod hu).mul_bdd hc.aestronglyMeasurable (Eventually.of_forall fun p =>
      by rw [Complex.norm_real];exact hb _)
  have he := integral_integral_swap (f:=fun x y => V x * U y * (φ (x-y):ℂ)) hi
  unfold bracket convolution
  simp_rw [← integral_const_mul]
  convert he using 1
  · simp only [mul_assoc]
  · apply integral_congr_ae
    filter_upwards with y
    apply integral_congr_ae
    filter_upwards with x
    ring

theorem bracket_jet (hu : Jet i U V) (hw : Jet i W Y)
    (hf : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hsym : ∀ x, φ (-x) = φ x) :
    bracket V φ W = - bracket Y φ U := by
  rw [switch hw.integrable hu.mem hf.continuous hs]
  simp_rw [hu.right hf hs,mul_neg]
  rw [integral_neg]
  congr 1
  change (∫ y, W y * (∫ x, U x * (d i φ (x-y):ℂ))) = _
  rw [← switch hw.integrable hu.integrable (d_cont i hf) (d_support _ hs),
    switch hu.integrable hw.mem hf.continuous hs]
  unfold bracket convolution
  apply integral_congr_ae
  filter_upwards with x
  rw [← hw.left hf hs]
  apply congrArg
  apply integral_congr_ae
  filter_upwards with y
  rw [← neg_sub y x,hsym]

#print axioms localized
#print axioms bracket_jet
end Helmholtz.Instability.P1HS.Cone.Source.Multiplier
end

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff ComplexConjugate RealInnerProductSpace
open Helmholtz.Direct.Comparison Helmholtz.HourD
open Helmholtz.WaveWindow.Control 
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.Concentration (basisVec)
namespace Helmholtz.Instability.P1HS.Cone.Source.Multiplier
local notation "Pt" => Helmholtz.Data.Plane
variable {U V W Y : Pt → ℂ} {i : Fin 2} {R : ℝ} {φ : Pt → ℝ}
set_option maxHeartbeats 1200000
open BesselFlux (cap mass mass_nonneg mass_le mean_le liftRadius small)

theorem translate (φ : Pt → ℝ) (U : Pt → ℂ) (x : Pt) :
    convolution φ U x = ∫ y, φ y • U (x-y) := by
  rw [← integral_sub_left_eq_self (fun y => φ y • U (x-y)) volume x]
  simp only [convolution,sub_sub_cancel,Complex.real_smul,mul_comm]

theorem mean_const (n : ℕ) : (∫ y in (univ : Set Pt), mass 0 n y) = 1 := by
  rw [setIntegral_univ]
  exact (cap 0 n).integral_normed

theorem approx_cont (hu : Continuous U) (hs : HasCompactSupport U) (n : ℕ) :
    Continuous (convolution (mass 0 n) U) := by
  obtain ⟨M,_,hM⟩ := bound_compact hu hs
  have hc : Continuous (mass 0 n) := (cap 0 n).continuous_normed
  have hi : Integrable (mass 0 n) := (cap 0 n).integrable_normed
  have he : convolution (mass 0 n) U =
      fun x => ∫ y, mass 0 n y • U (x-y) := funext (translate _ _)
  rw [he]
  refine continuous_of_dominated (bound:=fun y => mass 0 n y * M) ?_ ?_
    (hi.mul_const M) ?_
  · intro x
    exact (hc.smul (hu.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · intro x
    filter_upwards with y
    rw [norm_smul,Real.norm_of_nonneg (mass_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left (hM _) (mass_nonneg _ _ _)
  · filter_upwards with y
    exact (continuous_const (y:=mass 0 n y)).smul (hu.comp (continuous_id.sub continuous_const))

theorem approx_limit (hu : Continuous U) (x : Pt) :
    Tendsto (fun n => convolution (mass 0 n) U x) atTop (𝓝 (U x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp (hu.continuousAt (x:=x))
    (ε/2) (half_pos hε)
  filter_upwards [small.eventually (gt_mem_nhds hδ)] with n hn
  have h₀ : HasCompactSupport (mass 0 n) := (cap 0 n).hasCompactSupport_normed
  have h₁ : Continuous (mass 0 n) := (cap 0 n).continuous_normed
  have ht : Integrable (fun y => mass 0 n y • U (x-y)) :=
    (h₁.smul (hu.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (h₀.smul_right)
  rw [translate,← setIntegral_univ,dist_eq_norm]
  refine lt_of_le_of_lt (mean_le (mean_const n) ht.integrableOn ?_) (half_lt_self hε)
  intro y hy
  rw [← dist_eq_norm]
  apply le_of_lt
  apply hc
  simpa [dist_eq_norm] using hy.trans hn

theorem bracket_limit (hv : Integrable V) (hu : Continuous U) (hs : HasCompactSupport U) :
    Tendsto (fun n => bracket V (mass 0 n) U) atTop (𝓝 (∫ x, V x * U x)) := by
  obtain ⟨M,_,hM⟩ := bound_compact hu hs
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖V x‖ * M)
    ?_ ?_ (hv.norm.mul_const M) ?_
  · filter_upwards with n
    exact hv.aestronglyMeasurable.mul (approx_cont hu hs n).aestronglyMeasurable
  · filter_upwards with n
    filter_upwards with x
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [translate,← setIntegral_univ]
    apply mass_le (mean_const n)
    intro y
    rw [norm_smul,Real.norm_of_nonneg (mass_nonneg _ _ _),mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _) (mass_nonneg _ _ _)
  · filter_upwards with x
    exact (approx_limit hu x).const_mul _

theorem integrated (hu : Jet i U V) (hw : Jet i W Y) :
    (∫ x, V x * W x + Y x * U x) = 0 := by
  have he (n : ℕ) : bracket V (mass 0 n) W = -bracket Y (mass 0 n) U :=
    bracket_jet hu hw (cap 0 n).contDiff_normed (cap 0 n).hasCompactSupport_normed
      ((cap 0 n).normed_neg)
  have h := tendsto_nhds_unique
    ((bracket_limit hu.mem hw.cont hw.compact).congr' (Eventually.of_forall he))
    (bracket_limit hw.mem hu.cont hu.compact).neg
  obtain ⟨M,_,hM⟩ := bound_compact hu.cont hu.compact
  obtain ⟨N,_,hN⟩ := bound_compact hw.cont hw.compact
  rw [integral_add (hu.mem.mul_bdd hw.cont.aestronglyMeasurable (Eventually.of_forall hN))
    (hw.mem.mul_bdd hu.cont.aestronglyMeasurable (Eventually.of_forall hM)),h,neg_add_cancel]

#print axioms integrated
end Helmholtz.Instability.P1HS.Cone.Source.Multiplier
end

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff ComplexConjugate RealInnerProductSpace
open Helmholtz.Direct.Comparison Helmholtz.HourD
open Helmholtz.WaveWindow.Control 
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.Concentration (basisVec)
namespace Helmholtz.Instability.P1HS.Cone.Source.Multiplier
local notation "Pt" => Helmholtz.Data.Plane
variable {U V W Y : Pt → ℂ} {i : Fin 2} {R : ℝ} {φ : Pt → ℝ}
set_option maxHeartbeats 1200000

def mixTerm (i : Fin 2) (φ : Pt → ℝ) (U V : Pt → ℂ) (x : Pt) :=
  d i φ x * ‖U x‖^2 + 2*φ x*((U x).re*(V x).re + (U x).im*(V x).im)

theorem d_off (i : Fin 2) {x : Pt} (hx : x ∉ tsupport φ) : d i φ x = 0 := by
  have h : φ =ᶠ[𝓝 x] fun _ => (0:ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [d,h.fderiv_eq (𝕜 := ℝ)]
  simp

theorem mix_off (i : Fin 2) {x : Pt} (hx : x ∉ tsupport φ) :
    mixTerm i φ U V x = 0 := by
  simp [mixTerm,d_off i hx,image_eq_zero_of_notMem_tsupport hx]

theorem real_pair {ψ : Pt → ℝ} (hψ : ∀ x ∈ tsupport φ, ψ x = 1 ∧ d i ψ x = 0)
    (U V : Pt → ℂ) (x : Pt) :
    (velocity i U V φ x * conj (weighted U ψ x) +
        conj (velocity i U V ψ x) * weighted U φ x).re = mixTerm i φ U V x := by
  by_cases hx : x ∈ tsupport φ
  · obtain ⟨h1,h2⟩ := hψ x hx
    simp only [velocity,weighted,lift,Pi.mul_apply,mixTerm,h1,h2,
      Complex.ofReal_zero,Complex.ofReal_one,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.zero_im,Complex.zero_re,Complex.one_im,Complex.one_re,
      Complex.sq_norm,Complex.normSq_apply]
    ring
  simp [velocity,weighted,lift,d_off i hx,image_eq_zero_of_notMem_tsupport hx,mix_off i hx]

theorem integrable_pair (hu : Jet i U V) (hw : Jet i W Y) :
    Integrable (fun x => V x * W x + Y x * U x) := by
  obtain ⟨M,_,hM⟩ := bound_compact hu.cont hu.compact
  obtain ⟨N,_,hN⟩ := bound_compact hw.cont hw.compact
  exact (hu.mem.mul_bdd hw.cont.aestronglyMeasurable (Eventually.of_forall hN)).add
    (hw.mem.mul_bdd hu.cont.aestronglyMeasurable (Eventually.of_forall hM))

theorem mixed_zero {S : ℝ} (hS : 0 < S) (hR : S < R)
    (hu : Continuous U) (hv : WeakPartial R i U V)
    (hf : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Metric.closedBall (0:Pt) S) :
    IntegrableOn (mixTerm i φ U V) (ball R) ∧ (∫ x in ball R, mixTerm i φ U V x) = 0 := by
  let ψ : ContDiffBump (0:Pt) :=
    ⟨(2*S+R)/3,(S+2*R)/3,by linarith,by linarith⟩
  have hr : S < ψ.rIn := by change S < (2*S+R)/3;linarith
  have ht : ψ.rOut < R := by change (S+2*R)/3 < R;linarith
  have hp (x : Pt) (hx : x ∈ tsupport φ) : ψ x = 1 ∧ d i ψ x = 0 := by
    have he : (ψ : Pt → ℝ) =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
      have hx' : x ∈ Metric.ball (0:Pt) ψ.rIn := Metric.closedBall_subset_ball hr (hs hx)
      filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with y hy
      exact ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    refine ⟨he.eq_of_nhds,?_⟩
    rw [d,he.fderiv_eq (𝕜 := ℝ)]
    simp
  have hts : tsupport φ ⊆ ball R := hs.trans (Metric.closedBall_subset_ball hR)
  have hφ : HasCompactSupport φ :=
    (isCompact_closedBall (0:Pt) S).of_isClosed_subset (isClosed_tsupport _) hs
  have hts' : tsupport (ψ : Pt → ℝ) ⊆ ball R := by
    rw [ψ.tsupport_eq]
    exact Metric.closedBall_subset_ball ht
  have a := localized hu hv hf hφ hts
  have b := (localized hu hv ψ.contDiff ψ.hasCompactSupport hts').star
  have hi := integrable_pair a b
  have hc := hi.re
  have he := integral_re hi
  rw [integrated a b] at he
  have er (z : ℂ) : RCLike.re z = z.re := rfl
  simp_rw [er,real_pair hp] at hc he
  rw [Complex.zero_re] at he
  refine ⟨hc.integrableOn,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact he
  intro x hx
  exact mix_off _ (fun h => hx (hts h))

#print axioms mixed_zero
end Helmholtz.Instability.P1HS.Cone.Source.Multiplier
end

-- SourceGPS
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff ComplexConjugate RealInnerProductSpace
open Helmholtz.Direct.Comparison Helmholtz.HourD
open Helmholtz.WaveWindow.Control 
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.Concentration (basisVec)
namespace Helmholtz.Instability.P1HS.Cone.Source.Multiplier
local notation "Pt" => Helmholtz.Data.Plane
variable {U V W Y : Pt → ℂ} {i : Fin 2} {R : ℝ} {φ : Pt → ℝ}
set_option maxHeartbeats 1200000
variable {k μ S : ℝ} {m : Coef} {F : Pt → ℂ}

def coeff (m : Coef) (i : Fin 2) (x : Pt) := (m x-1)*x i
def componentField (A B : Pt → Pt) (i : Fin 2) (x : Pt) :=
  ((A x i:ℝ):ℂ) + Complex.I*((B x i:ℝ):ℂ)

theorem coeff_smooth (hm : ContDiff ℝ ∞ m) (i : Fin 2) : ContDiff ℝ ∞ (coeff m i) :=
  (hm.sub contDiff_const).mul (EuclideanSpace.proj i : Pt →L[ℝ] ℝ).contDiff

theorem coeff_support (m : Coef) (i : Fin 2) :
    tsupport (coeff m i) ⊆ tsupport (fun x => m x - 1) := by
  apply closure_mono
  intro x hx
  by_contra h
  exact hx (by rw [coeff,show m x - 1 = 0 from not_ne_iff.mp h,zero_mul])

theorem coeff_d (hm : ContDiff ℝ ∞ m) (i : Fin 2) (x : Pt) :
    d i (coeff m i) x = d i m x * x i + (m x-1) := by
  have hd := ((hm.differentiable (by simp) x).hasFDerivAt.sub_const (1:ℝ)).mul
    ((EuclideanSpace.proj i : Pt →L[ℝ] ℝ).hasFDerivAt (x:=x))
  have hb : basisVec i i = 1 := by fin_cases i <;> simp [basisVec]
  change fderiv ℝ ((fun x => m x - 1) * ⇑(EuclideanSpace.proj i : Pt →L[ℝ] ℝ)) x
    (basisVec i) = fderiv ℝ m x (basisVec i) * x i + (m x-1)
  rw [hd.fderiv]
  change (m x-1) * basisVec i i + x i * fderiv ℝ m x (basisVec i) = _
  rw [hb,mul_one]
  ring

theorem radial_d (m : Coef) (x : Pt) :
    fderiv ℝ m x x = d 0 m x*x 0 + d 1 m x*x 1 := by
  have hx : x = x 0 • basisVec 0 + x 1 • basisVec 1 := by
    ext i
    fin_cases i <;> simp [basisVec]
  calc
    _ = fderiv ℝ m x (x 0 • basisVec 0 + x 1 • basisVec 1) := congrArg (fderiv ℝ m x) hx
    _ = _ := by simp [d,mul_comm]

theorem correction_eq (hm : ContDiff ℝ ∞ m) (A B : Pt → Pt) (U : Pt → ℂ) (x : Pt) :
    correction m x (A x) (B x) (U x) =
      mixTerm 0 (coeff m 0) U (componentField A B 0) x +
      mixTerm 1 (coeff m 1) U (componentField A B 1) x := by
  simp only [correction,radial_d,mixTerm,coeff_d hm,coeff,componentField,
    PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_im,
    Complex.I_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem correction_zero (hS : 0 < S) (hR : S < R)
    (hu : Continuous U) (hm : ContDiff ℝ ∞ m)
    (hs : tsupport (fun x => m x - 1) ⊆ Metric.closedBall (0:Pt) S)
    {A B : Pt → Pt} (h : Gradients U R A B) :
    IntegrableOn (fun x => correction m x (A x) (B x) (U x)) (ball R) ∧
      (∫ x in ball R, correction m x (A x) (B x) (U x)) = 0 := by
  have hi (i : Fin 2) : IntegrableOn (mixTerm i (coeff m i) U (componentField A B i))
        (ball R) ∧ (∫ x in ball R, mixTerm i (coeff m i) U (componentField A B i) x) = 0 :=
    mixed_zero hS hR hu (h i) (coeff_smooth hm i) ((coeff_support _ _).trans hs)
  simp_rw [correction_eq hm]
  refine ⟨(hi 0).1.add (hi 1).1,?_⟩
  rw [integral_add (hi 0).1 (hi 1).1,(hi 0).2,(hi 1).2,add_zero]

open Helmholtz.Paper.SmoothRows (rawForced)
open Helmholtz.Concentration.LocalResolvent (radiates lap)

theorem shifted_weak (hw : rawForced k m U F) : rawForced k 1 U (boosted k m U F) := by
  intro ψ hc hs
  have he : (fun x => U x * (-lap ψ x - (k:ℂ)^2 * (((1:Coef) x):ℂ) * ψ x)
      - boosted k m U F x * ψ x) =
      (fun x => U x * (-lap ψ x - (k:ℂ)^2 * (m x:ℂ) * ψ x) - F x * ψ x) := by
    funext x
    simp only [boosted,Pi.one_apply,Complex.ofReal_one,Complex.ofReal_mul,
      Complex.ofReal_pow,Complex.ofReal_sub]
    ring
  dsimp only
  rw [he]
  exact hw ψ hc hs

theorem shifted_support (k : ℝ) (U : Pt → ℂ)
    (hm : tsupport (fun x => m x - 1) ⊆ Metric.closedBall (0:Pt) S)
    (hf : tsupport F ⊆ Metric.closedBall (0:Pt) S) :
    tsupport (boosted k m U F) ⊆ Metric.closedBall (0:Pt) S := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hn
  have h₁ := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (fun y => m y - 1) from fun h => hn (hm h))
  have h₂ : F x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hf h))
  change m x - 1 = 0 at h₁
  exact hx (by rw [boosted,h₁,mul_zero,Complex.ofReal_zero,zero_mul,h₂,add_zero])

theorem shifted_mem (k : ℝ) (hu : Continuous U) (hc : Continuous m)
    (hm : tsupport (fun x => m x - 1) ⊆ Metric.closedBall (0:Pt) S)
    (hf : MemLp F 2 volume) : MemLp (boosted k m U F) 2 volume := by
  let w := fun x => ((k^2*(m x-1):ℝ):ℂ) * U x
  have hw : Continuous w :=
    (Complex.continuous_ofReal.comp ((continuous_const (y:=k^2)).mul (hc.sub (continuous_const (y:=(1:ℝ)))))).mul hu
  have hs : HasCompactSupport w := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:Pt) S)
    intro x hx
    have h := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (fun y => m y - 1) from fun h => hx (hm h))
    change m x - 1 = 0 at h
    simp only [w,h,mul_zero,Complex.ofReal_zero,zero_mul]
  exact hf.add (hw.memLp_of_hasCompactSupport hs)

theorem flat_disk (hk : 0 < k) (hs : 3/2 < S) (hc : Continuous m)
    (hm : tsupport (fun x => m x - 1) ⊆ Metric.closedBall (0:Pt) S)
    (hf : MemLp F 2 volume) (ht : tsupport F ⊆ Metric.closedBall (0:Pt) S)
    (hu : Continuous U) (ho : radiates (1/k) U) (hw : rawForced k m U F) :
    OutgoingDisk 1 U (boosted k m U F) k S :=
  ⟨hk,hs,contDiff_const,fun _ => one_pos,fun _ _ => rfl,hu,shifted_mem k hu hc hm hf,
    shifted_support k U hm ht,shifted_weak hw,ho⟩

theorem gps_at_radius (g : ClassicalGreen) (hk : 0 < k) (hμ : 0 < μ) (hs : 3/2 < S) (hr : S < R)
    (hc : ContDiff ℝ ∞ m)
    (hm : tsupport (fun x => m x - 1) ⊆ Metric.closedBall (0:Pt) S)
    (hd : ∀ x, μ ≤ m x + fderiv ℝ m x x)
    (hf : MemLp F 2 volume) (ht : tsupport F ⊆ Metric.closedBall (0:Pt) S)
    (hu : Continuous U) (ho : radiates (1/k) U) (hw : rawForced k m U F) :
    μ*k^2 * (∫ x in ball R, ‖U x‖^2) ≤ 4*cost k μ R * (∫ x, ‖F x‖^2) := by
  have h := flat_disk hk hs hc.continuous hm hf ht hu ho hw
  have tr : RadialTrace quad half R 1 := fun x _ =>
    ⟨fun v => by rw [quad_first,one_mul],rfl⟩
  obtain ⟨A,B,ht',hi,hh⟩ :=
    signed_nonpositive (α:=half) (L:=1) g h hr quad_smooth contDiff_const tr zero_le_one
  obtain ⟨hj,he⟩ := correction_zero (by linarith : 0 < S) hr hu hc hm ht'
  have h₁ : IntegrableOn (fun x => ‖U x‖^2) (ball R) := (disk_mem R hu).norm.integrable_sq
  have h₂ : IntegrableOn (fun x => ‖F x‖^2) (ball R) := hf.norm.integrable_sq.integrableOn
  have h₃ : (∫ x in ball R, μ/2*k^2*‖U x‖^2 - 2*cost k μ R*‖F x‖^2) ≤
      ∫ x in ball R, signedDensity 1 quad half U (boosted k m U F) A B k R 1 x +
        k^2*correction m x (A x) (B x) (U x) := by
    apply setIntegral_mono_on ((h₁.const_mul _).sub (h₂.const_mul _))
      (hi.add (hj.const_mul _)) Metric.isOpen_ball.measurableSet
    intro x hx
    exact density_point hk hμ (hd x) (mem_ball.mp hx).le A B
  have hf' : (∫ x in ball R, ‖F x‖^2) = ∫ x, ‖F x‖^2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hh' : x ∉ tsupport F := fun h => hx (Metric.closedBall_subset_ball hr (ht h))
    simp [image_eq_zero_of_notMem_tsupport hh']
  rw [integral_add hi (hj.const_mul (k^2)),integral_const_mul,he,mul_zero,add_zero,
    integral_sub (h₁.const_mul (μ/2*k^2)) (h₂.const_mul (2*cost k μ R)),
    integral_const_mul,integral_const_mul,hf'] at h₃
  linarith only [h₃,hh]

#print axioms gps_at_radius
end Helmholtz.Instability.P1HS.Cone.Source.Multiplier
end



noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff ComplexConjugate RealInnerProductSpace
open Helmholtz.Direct.Comparison Helmholtz.HourD
open Helmholtz.WaveWindow.Control 
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.Concentration (basisVec)
namespace Helmholtz.Instability.P1HS.Cone.Source.Multiplier
local notation "Pt" => Helmholtz.Data.Plane
variable {U V W Y : Pt → ℂ} {i : Fin 2} {R : ℝ} {φ : Pt → ℝ}
set_option maxHeartbeats 1200000
open Helmholtz.Paper.SmoothRows (rawForced)
open Helmholtz.Concentration.LocalResolvent (radiates lap)
variable {k μ S t : ℝ} {m : Coef} {F : Pt → ℂ} {H : Radial.Profile}

theorem shifted_back (hw : rawForced k 1 U (boosted k m U F)) : rawForced k m U F := by
  intro ψ hc hs
  have he : (fun x => U x * (-lap ψ x - (k:ℂ)^2 * (m x:ℂ) * ψ x) - F x * ψ x) =
      (fun x => U x * (-lap ψ x - (k:ℂ)^2 * (((1:Coef) x):ℂ) * ψ x)
      - boosted k m U F x * ψ x) := by
    funext x
    simp only [boosted,Pi.one_apply,Complex.ofReal_one,Complex.ofReal_mul,
      Complex.ofReal_pow,Complex.ofReal_sub]
    ring
  dsimp only
  rw [he]
  exact hw ψ hc hs

theorem boosted_scale (t k : ℝ) (m : Coef) (U F : Pt → ℂ) :
    forcing t (boosted k m U F) =
      boosted (t*k) (pull t m) (pull t U) (forcing t F) := by
  funext x
  simp only [forcing,pull,boosted,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem repr (c : ClassicalFacts H) (hk : 0 < k) (hc : Continuous m)
    (hm : tsupport (fun x => m x - 1) ⊆ Metric.closedBall (0:Pt) S)
    (hf : MemLp F 2 volume) (hs : tsupport F ⊆ Metric.closedBall (0:Pt) S)
    (hu : Continuous U) (ho : radiates (1/k) U) (hw : rawForced k m U F) :
    U = freeField H k (boosted k m U F) := by
  have ht : HasCompactSupport (boosted k m U F) :=
    (isCompact_closedBall (0:Pt) S).of_isClosed_subset (isClosed_tsupport _)
      (shifted_support k U hm hs)
  obtain ⟨h₁,h₂,h₃⟩ := c.green k hk _ (shifted_mem k hu hc hm hf) ht
  apply sub_eq_zero.mp
  exact c.unique 1 contDiff_const (fun _ => zero_lt_one) (fun _ _ => rfl) _ hk _
    (hu.sub h₁) (homogeneous_difference (shifted_weak hw) h₂ (ae_of_all _ fun _ => rfl))
    (ho.sub h₃)

theorem dilated_field (c : ClassicalFacts H) (hk : 0 < k) (ht : 0 < t) (hc : Continuous m)
    (hm : tsupport (fun x => m x - 1) ⊆ Metric.closedBall (0:Pt) S)
    (hf : MemLp F 2 volume) (hs : tsupport F ⊆ Metric.closedBall (0:Pt) S)
    (hu : Continuous U) (ho : radiates (1/k) U) (hw : rawForced k m U F) :
    Continuous (pull t U) ∧ radiates (1/(t*k)) (pull t U) ∧
      rawForced (t*k) (pull t m) (pull t U) (forcing t F) := by
  have hsub := shifted_support k U hm hs
  have hs' : tsupport (forcing t (boosted k m U F)) ⊆ Metric.closedBall (0:Pt) (S/t) :=
    scale_support ht hsub (fun x hx => by rw [forcing,hx,mul_zero])
  have hc' : HasCompactSupport (forcing t (boosted k m U F)) :=
    (isCompact_closedBall (0:Pt) (S/t)).of_isClosed_subset (isClosed_tsupport _) hs'
  have h := c.green _ (mul_pos ht hk) _ (force_mem ht (shifted_mem k hu hc hm hf)) hc'
  have he := repr c hk hc hm hf hs hu ho hw
  rw [← scale_solution ht,← he] at h
  rw [boosted_scale] at h
  exact ⟨h.1,h.2.2,shifted_back h.2.1⟩

theorem plane_of_green (c : ClassicalFacts H) : PlaneEstimate := by
  intro k μ R hk hμ hR m hc _ _ hm hd F U hf hs hu ho hw
  obtain ⟨S,hS,hS',hsub⟩ := compact_radius hR
    ((isClosed_tsupport (fun x => m x - 1)).union (isClosed_tsupport F))
    (union_subset hm hs)
  have hm' := (show tsupport (fun x => m x - 1) ⊆ Metric.closedBall (0:Pt) S from
    subset_union_left.trans hsub)
  have hs' := (show tsupport F ⊆ Metric.closedBall (0:Pt) S from
    subset_union_right.trans hsub)
  let t := R/2
  have ht : 0 < t := half_pos hR
  have he : R/t = 2 := by unfold t;field_simp
  let s := max (7/4) (S/t)
  have h₁ : 3/2 < s := lt_of_lt_of_le (by norm_num : (3:ℝ)/2 < 7/4) (le_max_left _ _)
  have h₂ : s < R/t :=
    max_lt (by rw [he]; norm_num) (div_lt_div_of_pos_right hS' ht)
  have hb : Metric.closedBall (0:Pt) (S/t) ⊆ Metric.closedBall (0:Pt) s :=
    Metric.closedBall_subset_closedBall (le_max_right _ _)
  have ham : tsupport (fun x => pull t m x - 1) ⊆ Metric.closedBall (0:Pt) s :=
    (scale_support ht hm' (g:=fun x => pull t m x - 1) (fun _ hx => hx)).trans hb
  have haf : tsupport (forcing t F) ⊆ Metric.closedBall (0:Pt) s :=
    (scale_support ht hs' (g:=forcing t F) (fun _ hx => by rw [forcing,hx,mul_zero])).trans hb
  obtain ⟨h₃,h₄,h₅⟩ := dilated_field c hk ht hc.continuous hm' hf hs' hu ho hw
  have h := gps_at_radius c.integration (mul_pos ht hk) hμ h₁ h₂
    (scale_smooth t hc) ham (scale_radial t hc hd) (force_mem ht hf) haf h₃ h₄ h₅
  rw [ball_norm ht R U,force_norm ht F,cost,scale_cost ht hk] at h
  convert h using 1
  · field_simp <;> rfl
  · field_simp <;> rfl

#print axioms plane_of_green
end Helmholtz.Instability.P1HS.Cone.Source.Multiplier
end

-- GreenTest

/- Compactly supported weak tests suffice for the Green identity. The Fourier
   variable in this argument has scale one, independent of the PDE parameter. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open InnerProductSpace Laplacian
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.ProbeEnergy
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
set_option maxHeartbeats 1200000
local notation "X" => Waves area
variable {D : Set ℂ} {φ : C(ℂ,ℝ)} {u g a b : X} {h : ℝ} {M : Model ℂ}

def cross (u v : X) (ξ : ℂ) : ℝ :=
  (inner ℂ (sample 1 1 ξ u) (sample 1 1 ξ v)).re

theorem cross_mass (u v : X) :
    Integrable (cross u v) volume ∧
    (∫ ξ, cross u v ξ) = (2*π*1)^2 * (inner ℂ u v).re := by
  have he : cross u v =
      fun ξ => ((power 1 1 (u+v) ξ - power 1 1 u ξ) - power 1 1 v ξ) / 2 := by
    funext ξ
    unfold cross power sample
    rw [inner_add_right]
    have hh : ‖sample 1 1 ξ u + sample 1 1 ξ v‖^2 = ‖sample 1 1 ξ u‖^2 +
        2 * (inner ℂ (sample 1 1 ξ u) (sample 1 1 ξ v)).re + ‖sample 1 1 ξ v‖^2 :=
      norm_add_sq (𝕜:=ℂ) _ _
    unfold sample at hh
    linarith
  obtain ⟨hu,hu'⟩ := sample_mass one_pos u
  obtain ⟨hv,hv'⟩ := sample_mass one_pos v
  obtain ⟨hw,hw'⟩ := sample_mass one_pos (u+v)
  rw [he]
  refine ⟨((hw.sub hu).sub hv).div_const _,?_⟩
  have hi : Integrable (fun ξ => power 1 1 (u+v) ξ - power 1 1 u ξ) volume := hw.sub hu
  rw [integral_div,integral_sub hi hv,integral_sub hw hu,hu',hv',hw']
  have hh : ‖u+v‖^2 = ‖u‖^2 + 2*(inner ℂ u v).re + ‖v‖^2 :=
    norm_add_sq (𝕜:=ℂ) u v
  rw [hh]
  ring

theorem test_again (v : CompactTest) (hv : tsupport v.val ⊆ D)
    (hd : closure D ⊆ Metric.ball (0:ℂ) 4) (e : ℂ) {a : X} (ha : DerivativeOn D u a e) :
    inner ℂ (embed area (⟨fun x => diff e (diff e v.val) (coordinates x),
      (diff_smooth e (diff_smooth e v.property.1)).continuous.comp coordinates.continuous⟩ : C(Disk,ℂ))) u =
      -inner ℂ (testDiff v e) a := by
  have hs : tsupport (diff e v.val) ⊆ D := (tsupport_fderiv_apply_subset ℝ e).trans hv
  have hf := diff_smooth e v.property.1
  let w : CompactTest := ⟨⟨_,hf.continuous⟩,hf,by
    intro z hz
    by_contra hn
    have hh := hd (subset_closure (hs (subset_tsupport _ hn)))
    rw [Metric.mem_ball,dist_zero_right] at hh
    linarith⟩
  exact neg_eq_iff_eq_neg.mp (ha w hs).symm

def second (v : CompactTest) (e : ℂ) := embed area
    (⟨fun x => diff e (diff e v.val) (coordinates x),
      (diff_smooth e (diff_smooth e v.property.1)).continuous.comp coordinates.continuous⟩ : C(Disk,ℂ))

theorem kinetic_sides (v : CompactTest) (h : ℝ) :
    freeDifferential h v = (-(h:ℂ)^2) • (second v 1 + second v Complex.I) - insertTest v := by
  unfold freeDifferential second insertTest
  rw [← map_add,← map_smul,← map_sub]
  apply congrArg (embed area)
  apply ContinuousMap.ext
  intro x
  change kinetic h v.val (coordinates x) =
    (-(h:ℂ)^2) • (diff 1 (diff 1 v.val) (coordinates x) +
      diff Complex.I (diff Complex.I v.val) (coordinates x)) - v.val (coordinates x)
  rw [kinetic,lap_sides v.property.1,Complex.real_smul]
  push_cast
  rfl

theorem refractive_split (M : Model ℂ) (u : X) :
    spatial (refractive M) u = u + baseOp area coordinates M u := by
  apply Lp.ext
  filter_upwards [pointwise_ae area (value (refractive M)) u,
    pointwise_ae area (baseValue coordinates M) u,Lp.coeFn_add u (baseOp area coordinates M u)]
    with x hx hy hz
  rw [hz,Pi.add_apply,spatial,hx,baseOp,hy]
  simp [value,refractive,baseValue,add_mul]

theorem first_form (v : CompactTest) (hv : tsupport v.val ⊆ D)
    (hd : closure D ⊆ Metric.ball (0:ℂ) 4)
    (hw : Weak insertTest (freeDifferential h) (baseOp area coordinates M) u g)
    (ha : DerivativeOn D u a 1) (hb : DerivativeOn D u b Complex.I) :
    (h:ℂ)^2 * (inner ℂ (testDiff v 1) a + inner ℂ (testDiff v Complex.I) b) =
      inner ℂ (insertTest v) (spatial (refractive M) u + g) := by
  have he := hw v
  rw [differential,inner_sub_left,← adjoint_inner_right,self_base,kinetic_sides,
    inner_sub_left,inner_smul_left,inner_add_left] at he
  unfold second at he
  rw [test_again v hv hd _ ha,test_again v hv hd _ hb,map_neg,map_pow,Complex.conj_ofReal] at he
  rw [refractive_split,inner_add_right,inner_add_right]
  linear_combination he

theorem probe_exists (hd : closure D ⊆ Metric.ball (0:ℂ) 4)
    (hs : ContDiff ℝ ∞ φ) (ht : tsupport φ ⊆ D) (ξ : ℂ) :
    ∃ v : CompactTest, tsupport v.val ⊆ D ∧ insertTest v = embed area (probe φ 1 ξ) ∧
      ∀ e : ℂ, testDiff v e = embed area (probe (derivCut φ hs e) 1 ξ) +
        (((inner ℝ e ξ / 1 : ℝ):ℂ)*Complex.I) • embed area (probe φ 1 ξ) := by
  let f := cplx φ * carrierWave 1 ξ
  have hf : ContDiff ℝ ∞ f := (cplx_smooth hs).mul (carrier_smooth _ _)
  have hf' : tsupport f ⊆ D := by
    apply Subset.trans _ ht
    apply closure_mono
    intro z hz
    exact fun hh => hz (by simp [f,cplx,show φ z = 0 from hh])
  let v : CompactTest := ⟨⟨f,hf.continuous⟩,hf,by
    intro z hz
    by_contra hne
    have hx := hd (subset_closure (hf' (subset_tsupport f hne)))
    rw [Metric.mem_ball,dist_zero_right] at hx
    linarith⟩
  refine ⟨v,hf',rfl,?_⟩
  intro e
  rw [testDiff,← map_smul,← map_add]
  congr 1
  apply ContinuousMap.ext
  intro x
  change diff e (cplx φ * carrierWave 1 ξ) (coordinates x) = _
  rw [diff_mul e (cplx_smooth hs) (carrier_smooth 1 ξ),diff_cplx hs]
  simp only [Pi.add_apply,Pi.mul_apply,carrier_diff,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,smul_eq_mul,probe,ContinuousMap.coe_mk,cplx,carrierWave]
  ring

def part (hs : ContDiff ℝ ∞ φ) (u a : X) (e ξ : ℂ) :=
  cross (spatial φ u) (spatial (derivCut φ hs e) a) ξ +
    cross (gradTerm φ hs u a e) (spatial φ a) ξ

theorem part_eq (hd : closure D ⊆ Metric.ball (0:ℂ) 4)
    (hs : ContDiff ℝ ∞ φ) (ht : tsupport φ ⊆ D) (ξ e : ℂ)
    (ha : DerivativeOn D u a e) (v : CompactTest)
    (he : testDiff v e = embed area (probe (derivCut φ hs e) 1 ξ) +
        (((inner ℝ e ξ / 1 : ℝ):ℂ)*Complex.I) • embed area (probe φ 1 ξ)) :
    (inner ℂ (sample φ 1 ξ u) (inner ℂ (testDiff v e) a)).re = part hs u a e ξ := by
  rw [he,inner_add_left,inner_smul_left,part,cross,cross,
    gradient_sample hd ha hs ht,sample_spatial,sample_spatial,sample_spatial]
  change (inner ℂ (sample φ 1 ξ u) (sample (derivCut φ hs e) 1 ξ a +
    conj (((inner ℝ e ξ / 1 : ℝ):ℂ)*Complex.I) * sample φ 1 ξ a)).re = _
  have hmul (c x y : ℂ) : inner ℂ x (conj c * y) = inner ℂ (c*x) y := by
    change inner ℂ x (conj c • y) = inner ℂ (c • x) y
    rw [inner_smul_right,inner_smul_left]
  rw [inner_add_right,Complex.add_re,hmul]

theorem part_integral (hs : ContDiff ℝ ∞ φ) (u a : X) (e : ℂ) :
    Integrable (part hs u a e) volume ∧
      (∫ ξ, part hs u a e ξ) = (2*π*1)^2 * energyTerm φ hs u a e := by
  obtain ⟨h₁,h₂⟩ := cross_mass (spatial φ u) (spatial (derivCut φ hs e) a)
  obtain ⟨h₃,h₄⟩ := cross_mass (gradTerm φ hs u a e) (spatial φ a)
  refine ⟨h₁.add h₃,?_⟩
  unfold part
  have hr (x y : X) : (inner ℂ x y).re = (inner ℂ y x).re := inner_re_symm (𝕜:=ℂ) x y
  have hx : (inner ℂ (spatial φ u) (spatial (derivCut φ hs e) a)).re =
      (inner ℂ (spatial φ a) (spatial (derivCut φ hs e) u)).re := by
    rw [hr (spatial φ u),← adjoint_inner_right (spatial (derivCut φ hs e)),spatial_self,
      spatial_exchange,← adjoint_inner_left (spatial φ),spatial_self]
  rw [integral_add h₁ h₃,h₂,h₄,energyTerm,← adjoint_inner_left (spatial φ) _ a,spatial_self,
    inner_add_right,Complex.add_re,hx,hr (gradTerm φ hs u a e)]
  ring

theorem balance (hd : closure D ⊆ Metric.ball (0:ℂ) 4)
    (hw : Weak insertTest (freeDifferential h) (baseOp area coordinates M) u g)
    (ha : DerivativeOn D u a 1) (hb : DerivativeOn D u b Complex.I)
    (hs : ContDiff ℝ ∞ φ) (ht : tsupport φ ⊆ D) (ξ : ℂ) :
    h^2 * (part hs u a 1 ξ + part hs u b Complex.I ξ) =
      cross (spatial φ u) (spatial (refractive M) (spatial φ u) + spatial φ g) ξ := by
  obtain ⟨v,hv,hi,hp⟩ := probe_exists hd hs ht ξ
  have he := first_form v hv hd hw ha hb
  rw [hi] at he
  rw [← part_eq hd hs ht ξ _ ha v (hp 1),← part_eq hd hs ht ξ _ hb v (hp Complex.I),
    cross,spatial_exchange (refractive M),← map_add,sample_spatial,sample_spatial]
  rw [← Complex.add_re,← inner_add_right]
  change h^2 * _ = (inner ℂ (sample φ 1 ξ u)
    (inner ℂ (embed area (probe φ 1 ξ)) (spatial (refractive M) u + g))).re
  rw [← he]
  have mul' (x y : ℂ) : (inner ℂ x ((h:ℂ)^2 * y)).re = h^2 * (inner ℂ x y).re := by
    change (inner ℂ x ((h:ℂ)^2 • y)).re = _
    rw [inner_smul_right,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
  rw [mul']

theorem tested : GreenTesting := by
  intro M h _ u g hw D _ hd a b ha hb φ hs ht
  have he := congrArg (fun f : ℂ → ℝ => ∫ ξ, f ξ) (funext (balance hd hw ha hb hs ht))
  obtain ⟨hi,h₁⟩ := part_integral hs u a 1
  obtain ⟨hj,h₂⟩ := part_integral hs u b Complex.I
  rw [integral_const_mul,integral_add hi hj,h₁,h₂,(cross_mass _ _).2] at he
  apply mul_left_cancel₀ (by positivity : (2*π*1)^2 ≠ 0)
  linear_combination he

#print axioms cross_mass
#print axioms tested
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.ProbeEnergy
end
