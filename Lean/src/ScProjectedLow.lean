import ScLowAngular

/-!
Lemma 4.7, lines 1158–1165. Exact projected physical
kernel for the low-low residual in L²(dx), with angular
and spectral representatives used only almost everywhere.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


variable {a b h L C : ℝ} {χ : ℝ → ℝ} {R U : ResolvingRows}
variable {M : Signal →L[ℂ] BandData a b} {Y : BandData a b}
variable {W : Kernel} {m n q : Medium} {s t : ResolvingRows} {v : Signal}

theorem projected_row {R : FieldPair}
    (hm : measuresRows χ R M) (Y : BandData a b) (h : ℝ) :
    ∀ᵐ x : Plane, projectBand h M Y x = ∫ E, (gramScale h:ℂ)⁻¹ *
      inner ℂ (bandProfile χ R (x,E)) (Y E) ∂bandMeasure a b := by
  obtain ⟨K,hV,hK⟩ := hm
  filter_upwards [hV Y,Lp.coeFn_smul ((gramScale h:ℂ)⁻¹) (adjoint M Y)] with x hx hs
  rw [projectBand,ContinuousLinearMap.smul_apply,hs,Pi.smul_apply,smul_eq_mul,
    hx,L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hK x] with E he
  rw [he]

def lowAngular (rev : Bool) (L h : ℝ) (χ : ℝ → ℝ) (m q : Medium)
    (W : Kernel) (s t : ResolvingRows) (v : Signal) (E : ℝ) : TwoAngles :=
  (χ E:ℂ) • orderedInteraction rev
    (lowRow L E m q (W E) (s (Real.sqrt E/h)))
    (diskRow L (t (Real.sqrt E/h))) v

def projectedIntegral (a b h : ℝ) (χ : ℝ → ℝ) (m n q : Medium) (W : Kernel)
    (R U s t : ResolvingRows) (v : Signal) (x : Plane) :=
  ∫ E, lowProduct h E (χ E) m n q (W E) (R E x) (U E x)
    (s (Real.sqrt E/h)) (t (Real.sqrt E/h)) v ∂bandMeasure a b

theorem projected_low {rev : Bool} (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h)
    (hm : ∀ x, 0 < m x) (hn : ∀ x, 0 < n x)
    (hs : ∀ k ∈ Icc (a/h) (b/h),
      rowControl (diskRow L (s k)) C ∧ rowControl (diskRow L (t k)) C)
    (hk : ∀ E ∈ Icc (a^2) (b^2), Continuous (Function.uncurry (lowKernel E m q (W E))) ∧
      ∃ D : ℝ, ∀ x y, ‖lowKernel E m q (W E) x y‖ ≤ D)
    (hq : ∀ x, L < ‖x‖ → q x = 0) (hv : onDisk L v)
    (hM : measuresRows χ (orderRows rev R U) M)
    (hy : ∀ᵐ E ∂bandMeasure a b, Y E = lowAngular rev L h χ m q W s t v E) :
    ∀ᵐ x : Plane, projectBand h M Y x = projectedIntegral a b h χ m n q W R U s t v x := by
  filter_upwards [projected_row hM Y h] with x hx
  rw [hx]
  apply integral_congr_ae
  have hE : ∀ᵐ E ∂bandMeasure a b, E ∈ Icc (a^2) (b^2) := ae_restrict_mem measurableSet_Icc
  filter_upwards [hE,hy] with E hE' hY
  obtain ⟨h₁,h₂⟩ := hs _ (wave_range ha hh hab hE')
  obtain ⟨hc,D,hD⟩ := hk E hE'
  have he : bandProfile χ (orderRows rev R U) (x,E) =
      (χ E:ℂ) • inOrder rev (R E x) (U E x) := by cases rev <;> rfl
  rw [hY,he]
  exact angular_low_identity hh hm hn h₁ h₂ hc hD hq hv rev _ _ _

#print axioms projected_row
#print axioms projected_low

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
