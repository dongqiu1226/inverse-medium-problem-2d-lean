import ScBandSpace

/-!
Paper lines 950–955 and 1071–1083. Define the row of
χ M_B in L²(dE ; L²(ν × ν)). Its two factors use the same
physical masks, fields, and k = √E/h as the row estimate.
Since ν is unnormalized, angularPair includes (2π)⁻¹.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


abbrev ResolvingRows := ℝ → RowFamily
abbrev FieldPair := ResolvingRows × ResolvingRows
abbrev SpatialKernel := Plane → Plane → ℂ

def maskRow (h : ℝ) (κ : SpatialKernel) (A : Mask)
    (m : Plane → ℝ) (u : ResolvingRows) : ResolvingRows :=
  fun E ↦ applyMask h κ A (weighted m (u (Real.sqrt E/h)))

def maskPair (h : ℝ) (κ : SpatialKernel) (B : Mask × Mask)
    (m n : Plane → ℝ) (u v : ResolvingRows) : FieldPair :=
  (maskRow h κ B.1 m u,maskRow h κ B.2 n v)

def bandProfile (χ : ℝ → ℝ) (R : FieldPair) (z : Plane × ℝ) : TwoAngles :=
  ((χ z.2):ℂ) • angularPair (R.1 z.2 z.1) (R.2 z.2 z.1)

def measuresRows {a b : ℝ} (χ : ℝ → ℝ) (R : FieldPair)
    (M : Signal →L[ℂ] BandData a b) : Prop :=
  ∃ K : Plane → BandData a b, Represents (adjoint M) K ∧
    ∀ x, ∀ᵐ E ∂bandMeasure a b, K x E = bandProfile χ R (x,E)

theorem tensor_continuous :
    Continuous (fun p : CircleL2 × CircleL2 ↦ tensorVector p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let B := fun x : CircleL2 × CircleL2 ↦ ‖x.1-p.1‖*‖x.2‖ + ‖p.1‖*‖x.2-p.2‖
  have hc : Continuous B := by unfold B; fun_prop
  have he : B p = 0 := by simp [B]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(hc.tendsto p).eventually (Iio_mem_nhds (he.trans_lt hε))] with x hx
  rw [dist_eq_norm]
  exact (pair_distance _ _ _ _).trans_lt hx

theorem profile_continuous {χ : ℝ → ℝ} {R : FieldPair}
    (hw : Continuous χ) (hr : Continuous (fun z : Plane × ℝ ↦ R.1 z.2 z.1))
    (hs : Continuous (fun z : Plane × ℝ ↦ R.2 z.2 z.1)) :
    Continuous (bandProfile χ R) :=
  (Complex.continuous_ofReal.comp (hw.comp continuous_snd)).smul
    ((continuous_const (y := (((2*Real.pi:ℝ):ℂ)⁻¹))).smul
      (tensor_continuous.comp (hr.prodMk hs)))

theorem create_measurement (a b : ℝ) {χ : ℝ → ℝ} {R : FieldPair}
    (hc : Continuous (bandProfile χ R))
    {S : Set Plane} (hs : IsCompact S)
    (hS : ∀ x ∉ S, ∀ E, R.1 E x = 0 ∨ R.2 E x = 0) :
    ∃ M : Signal →L[ℂ] BandData a b, measuresRows χ R M := by
  have hz (x : Plane) (hx : x ∉ S) (E : ℝ) : bandProfile χ R (x,E) = 0 := by
    apply norm_eq_zero.mp
    rw [bandProfile,norm_smul,angular_pair_norm]
    rcases hS x hx E with h | h <;> simp [h]
  obtain ⟨K,hK,he⟩ := compact_band_rows a b hc hs hz
  obtain ⟨V,hv⟩ := row_operator_exists hK
  exact ⟨adjoint V,K,by rwa [adjoint_adjoint],he⟩

theorem weak_measurement {a b : ℝ} {χ : ℝ → ℝ} {R : FieldPair}
    {M : Signal →L[ℂ] BandData a b} (hm : measuresRows χ R M)
    (f : Signal) (u : BandData a b) :
    inner ℂ u (M f) =
    ∫ x : Plane, (∫ E, inner ℂ (u E) (bandProfile χ R (x,E)) ∂bandMeasure a b) * f x := by
  obtain ⟨K,hv,hK⟩ := hm
  have he := (measured_row hv f u).2
  rw [adjoint_adjoint] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards with x
  rw [L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hK x] with E hE
  rw [hE]


def densityPair (h : ℝ) (r s : CircleL2) : ℂ :=
  gram r s / ((4*Real.pi*h^2:ℝ):ℂ)

def productKernel (a b h : ℝ) (χ : ℝ → ℝ) (R S : FieldPair) (x y : Plane) : ℂ :=
  (h:ℂ)^2 * ∫ E, (χ E:ℂ)^2 *
    densityPair h (R.1 E x) (S.1 E y) *
    densityPair h (R.2 E x) (S.2 E y) ∂bandMeasure a b

def gramScale (h : ℝ) := (4*Real.pi*h)^2

theorem profile_inner {h : ℝ} (hh : 0 < h) (χ : ℝ → ℝ) (R S : FieldPair)
    (x y : Plane) (E : ℝ) :
    inner ℂ (bandProfile χ R (x,E)) (bandProfile χ S (y,E)) =
      (gramScale h:ℂ) * ((h:ℂ)^2 * ((χ E:ℂ)^2 *
        densityPair h (R.1 E x) (S.1 E y) *
        densityPair h (R.2 E x) (S.2 E y))) := by
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have ht : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  rw [bandProfile,bandProfile,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    angular_pair_inner]
  unfold gramScale densityPair
  push_cast
  field_simp [hp,ht] <;> ring

/-- (4πh)² T_{B,C} = (χ M_B)* (χ M_C). The density
factor has h² in its denominator. The norm scaling has h. -/
theorem product_gram {a b h : ℝ} (hh : 0 < h) {χ : ℝ → ℝ} {R S : FieldPair}
    {M N : Signal →L[ℂ] BandData a b}
    (hm : measuresRows χ R M) (hn : measuresRows χ S N)
    {T : Op} (ht : kernelAction T (productKernel a b h χ R S)) :
    (gramScale h : ℂ) • T = (adjoint M).comp N := by
  obtain ⟨K,hv,hK⟩ := hm
  obtain ⟨L,hw,hL⟩ := hn
  have h := physical_gram hv hw
  rw [adjoint_adjoint] at h
  apply kernel_unique (scale_kernel ht _)
  apply equal_kernel h
  intro x y
  rw [L2.inner_def,productKernel,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hK x,hL y] with E h₁ h₂
  rw [h₁,h₂]
  exact profile_inner hh _ _ _ _ _ _

#print axioms tensor_continuous
#print axioms profile_continuous
#print axioms create_measurement
#print axioms weak_measurement
#print axioms profile_inner
#print axioms product_gram

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
