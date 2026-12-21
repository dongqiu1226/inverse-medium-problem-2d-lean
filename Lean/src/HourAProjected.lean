import HourAThree

/-!
The projected h^(1/2) estimate, Lemma 4.7. The two orientations
use a common time normalization, with the order of the angular tensor
selected by rev. Both fields in a single correction are smooth.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Causal
open MeasureTheory Set Filter Metric
open Helmholtz.Paper.SmoothRows (weighted)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.P1S4Integral (Field term)
open Helmholtz.P1S4Actual (Test)
open scoped Real ComplexConjugate

variable {a b h L T A S : ℝ} {W : Kernel}
    {m n p : Plane → ℝ} {χ : ℝ → ℝ} {s t : ResolvingRows} {z : Signal}
    {M : Signal →L[ℂ] BandData a b} {rev : Bool} {Ω : Set Plane}

/-- Individual, unintegrated leg information. The two spectral
conditions concern the smoothed rows and the one-sided condition
concerns the resolvent on the two multiplier supports. -/
structure Correction (rev : Bool) (h T A L S : ℝ) (Ω : Set Plane)
    (χ : ℝ → ℝ) (m n p : Plane → ℝ) (W : Kernel) (s t : ResolvingRows)
    (z : Signal) (M : Signal →L[ℂ] BandData a b) where
  R : ResolvingRows
  U : ResolvingRows
  X : Kernel
  Y : Kernel
  J : Kernel
  ω : ℝ → ℝ
  q : Field
  v : Field
  c : Field
  qtest : Test q
  vtest : Test v
  zcont : Continuous c
  zeq : (z : Plane → ℂ) =ᵐ[volume] c
  qeq : ∀ y, ((p y / m y:ℝ):ℂ) = q y
  veq : ∀ᵐ y : Plane, z y / ((Real.sqrt (m y*n y):ℝ):ℂ) = v y
  qmass : (∫ y, ‖q y‖) ≤ A*h⁻¹*A
  vmass : (∫ y, ‖v y‖) ≤ A*h⁻¹*S
  measurement : measuresRows χ (orderRows rev R U) M
  compact : ∀ x ∉ Ω, ∀ E, R E x = 0
  clock : Continuous ω
  support : ∀ u ∉ times T, ω u = 0
  bounded : ∀ u ∈ times T, |ω u| ≤ A
  left : Selected T h A X
  right : Selected T h A Y
  center : Selected T h A J
  instantaneous : Instant T h A X J Y q v A S
  first : ∀ E ∈ Icc (a^2) (b^2), ∀ x ∈ Ω,
    DensityError h E A (factor h χ R s m E x) (timeKernel h ω X E x) q
  third : ∀ E ∈ Icc (a^2) (b^2), ∀ x ∈ Ω,
    DensityError h E A (factor h χ U t n E x) (timeKernel h ω Y E x) v
  second : ∀ E ∈ Icc (a^2) (b^2), ∀ z y, q z ≠ 0 → v y ≠ 0 →
    ‖W E y z - upperTime h ω (adjKernel J) E y z‖ ≤ A*h^8

def productCost (T A : ℝ) :=
  3*(cap T A A A)^3*A^2*A + timeCost T A A*A

def projectionCost (T A a b : ℝ) (Ω : Set Plane) :=
  Real.sqrt (volume.real Ω) * (bandMeasure a b).real univ * b^2 * productCost T A

theorem productCost_nn (T : ℝ) (ha : 0 ≤ A) : 0 ≤ productCost T A := by
  have hc := cap_nn T ha ha ha
  have ht := timeCost_nn T ha ha
  unfold productCost
  positivity

theorem projectionCost_nn (T : ℝ) (ha : 0 ≤ A) (a b : ℝ) (Ω : Set Plane) :
    0 ≤ projectionCost T A a b Ω := by
  have hc := productCost_nn T ha
  unfold projectionCost
  positivity

namespace Correction

variable (d : Correction rev h T A L S Ω χ m n p W s t z M)

theorem at_point (ha : 0 < a) (hh : 0 < h) (hu : h ≤ 1) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hm : Continuous m) (hn : Continuous n) (hs : positiveRows s) (ht : positiveRows t)
    (hw : joint W) {E : ℝ} (hE : E ∈ Icc (a^2) (b^2)) {x : Plane} (hx : x ∈ Ω) :
    ‖lowProduct h E (χ E) m n p (W E) (d.R E x) (d.U E x)
      (s (Real.sqrt E/h)) (t (Real.sqrt E/h)) z‖ ≤ b^2*h^2*productCost T A*S := by
  have hE' := (pow_pos ha 2).trans_le hE.1
  have herr := combine_legs hh hu hA hA hA d.clock d.support d.bounded d.left d.right d.center
    (factor_cont hm hs hh hE' χ d.R x) (factor_cont hn ht hh hE' χ d.U x) hw
    (d.first E hE x hx) (d.third E hE x hx) (d.second E hE)
  have hd := herr.bound hh (cap_nn T hA hA hA) hA hA hS d.qtest d.vtest d.qmass d.vmass
    (time_cont d.clock d.support d.left.1 h E x)
    (time_cont d.clock d.support d.right.1 h E x)
    (middle_cont d.clock d.support d.center.1 h E)
  have ht' := averaged hh hA hA hA hS d.clock d.support d.bounded d.left.1 d.right.1
    d.center.1 d.qtest d.vtest d.instantaneous x E
  rw [low_term E h x χ d.R d.U s t W m n p z d.q d.v d.qeq d.veq,norm_mul,norm_mul,
    norm_pow,Complex.norm_of_nonneg hh.le,Complex.norm_of_nonneg hE'.le]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hE.2 (sq_nonneg _))
    ((norm_le_norm_sub_add _ _).trans (add_le_add hd ht')) (norm_nonneg _)
    (by positivity)).trans_eq ?_
  unfold productCost
  ring

theorem outside (x : Plane) (hx : x ∉ Ω) :
    projectedIntegral a b h χ m n p W d.R d.U s t z x = 0 := by
  have h0 (A : Helmholtz.Radial.Circle.CircleL2) : densityPair h 0 A = 0 := by
    simp [densityPair,Helmholtz.Paper.SmoothRows.gram]
  simp only [projectedIntegral,d.compact x hx,lowProduct,h0,zero_mul,integral_zero,mul_zero]

theorem spatial_bound (ha : 0 < a) (hh : 0 < h) (hu : h ≤ 1) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hm : Continuous m) (hn : Continuous n) (hs : positiveRows s) (ht : positiveRows t)
    (hw : joint W) (x : Plane) (hx : x ∈ Ω) :
    ‖projectedIntegral a b h χ m n p W d.R d.U s t z x‖ ≤
      (bandMeasure a b).real univ * (b^2*h^2*productCost T A*S) := by
  letI := finite_band a b
  have hE : ∀ᵐ E ∂bandMeasure a b, E ∈ Icc (a^2) (b^2) := ae_restrict_mem measurableSet_Icc
  unfold projectedIntegral
  refine (norm_integral_le_of_norm_le (integrable_const (μ := bandMeasure a b)
    (b^2*h^2*productCost T A*S)) (hE.mono (fun _ hE' =>
    d.at_point ha hh hu hA hS hm hn hs ht hw hE' hx))).trans_eq ?_
  rw [integral_const,smul_eq_mul]

include d in
theorem project (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) (hu : h ≤ 1)
    (hA : 0 ≤ A) (hS : 0 ≤ S) (hΩ : IsCompact Ω)
    (hm : Continuous m) (hn : Continuous n) (hm' : ∀ x, 0 < m x) (hn' : ∀ x, 0 < n x)
    (hs : positiveRows s) (ht : positiveRows t) (hχ : Continuous χ)
    (hw : joint W) (hK : joint (fun E => lowKernel E m p (W E)))
    {C : ℝ} (hr : ∀ k ∈ Icc (a/h) (b/h),
      rowControl (diskRow L (s k)) C ∧ rowControl (diskRow L (t k)) C)
    (hk : ∀ E ∈ Icc (a^2) (b^2), ∃ D : ℝ, ∀ x y, ‖lowKernel E m p (W E) x y‖ ≤ D)
    (hp : ∀ x, L < ‖x‖ → p x = 0) (hz : onDisk L z) :
    ∃ Y : BandData a b, (∀ᵐ E ∂bandMeasure a b, Y E = lowAngular rev L h χ m p W s t z E) ∧
      ‖projectBand h M Y‖ ≤ projectionCost T A a b Ω*h^(1/2:ℝ)*S := by
  obtain ⟨Y,hy⟩ := low_lift rev ha hh hs ht hK hχ d.zcont d.zeq L b
  refine ⟨Y,hy,?_⟩
  have he := projected_low ha hab hh hm' hn' hr
    (fun E hE => ⟨hK.comp (continuous_const.prodMk continuous_id),hk E hE⟩)
    hp hz d.measurement hy
  let B := (bandMeasure a b).real univ * (b^2*h^2*productCost T A*S)
  have hprod := productCost_nn T hA
  have hb : 0 ≤ B := by unfold B; positivity
  have hi : Integrable (Ω.indicator (fun _ => B^2)) :=
    (integrable_indicator_iff hΩ.measurableSet).mpr (continuous_const.continuousOn.integrableOn_compact hΩ)
  have hsize : ‖projectBand h M Y‖ ≤ Real.sqrt (volume.real Ω)*B := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [signal_energy,mul_pow,Real.sq_sqrt (by positivity)]
    refine (integral_mono_ae (Lp.memLp (projectBand h M Y)).norm.integrable_sq hi ?_).trans_eq ?_
    · filter_upwards [he] with x hx
      rw [hx]
      by_cases ho : x ∈ Ω
      · rw [indicator_of_mem ho]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (d.spatial_bound ha hh hu hA hS hm hn hs ht hw x ho) 2
      · rw [indicator_of_notMem ho,d.outside x ho,norm_zero]
        norm_num
    · rw [integral_indicator hΩ.measurableSet,setIntegral_const,smul_eq_mul]
  have hpow : h^2 ≤ h^(1/2:ℝ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hh hu (by norm_num)
  refine hsize.trans ?_
  calc
    _ = projectionCost T A a b Ω*h^2*S := by unfold projectionCost B; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
      (projectionCost_nn T hA a b Ω)) hS
end Correction
end Helmholtz.Nontrapping.ShellGain.Causal
end
