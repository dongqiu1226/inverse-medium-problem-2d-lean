import ScLongTimeKernel

/-!
Lemmas 4.6 and 4.8. The Schur estimate uses actual kernels
and a fixed compact observation region. The short integral is
subtracted from the exact density product, not the model.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap
open Helmholtz.Nontrapping.EscapeGraph


variable {A B : Op} {K L : SpatialKernel}

theorem subtract_kernel (ha : kernelAction A K) (hb : kernelAction B L) :
    kernelAction (A-B) (fun x y ↦ K x y-L x y) := by
  intro f
  filter_upwards [ha f,hb f,Lp.coeFn_sub (A f) (B f)] with x hx hy he
  simp only [sub_mul]
  refine ⟨hx.1.sub hy.1,?_⟩
  rw [ContinuousLinearMap.sub_apply,he,Pi.sub_apply,hx.2,hy.2,integral_sub hx.1 hy.1]

theorem univ_mask (f : Signal) : mask univ MeasurableSet.univ f = f := by
  apply Lp.ext
  filter_upwards [mask_ae univ MeasurableSet.univ f] with x hx
  simpa using hx

def supportedPair (S : Set Plane) (K : SpatialKernel) : Prop :=
  ∀ x y, x ∉ S ∨ y ∉ S → K x y = 0

def area (S : Set Plane) := (volume S).toReal

theorem compact_schur {S : Set Plane} {D : ℝ} (hs : IsCompact S)
    (hk : kernelAction A K) (hm : Measurable (Function.uncurry K))
    (hS : supportedPair S K) (hd : 0 < D) (hb : ∀ x y, ‖K x y‖ ≤ D) :
    ‖A‖ ≤ D*(area S + 1) := by
  classical
  let w := S.indicator (fun _ ↦ (1:ℝ))
  have hi : Integrable w :=
    (integrable_indicator_iff hs.measurableSet).mpr (continuous_const.continuousOn.integrableOn_compact hs)
  have hn (x : Plane) : 0 ≤ w x := by
    by_cases h : x ∈ S <;> simp [w,h]
  have hw : (∫ x, w x) = area S := by
    rw [show w = S.indicator (fun _ ↦ (1:ℝ)) by rfl,integral_indicator hs.measurableSet,
      setIntegral_const,smul_eq_mul,mul_one]
    rfl
  have hb' (x : Plane) (_ : x ∈ (univ : Set Plane)) (y : Plane)
      (_ : y ∈ (univ : Set Plane)) : ‖K x y‖ ≤ D*w x ∧ ‖K x y‖ ≤ D*w y := by
    by_cases h : x ∉ S ∨ y ∉ S
    · rw [hS x y h,norm_zero]
      exact ⟨mul_nonneg hd.le (hn _),mul_nonneg hd.le (hn _)⟩
    push_neg at h
    simpa [w,h.1,h.2] using hb x y
  have h0 : 0 ≤ area S := ENNReal.toReal_nonneg
  apply ContinuousLinearMap.opNorm_le_bound A (by positivity)
  intro f
  have h := rectangle_bound hk hm MeasurableSet.univ MeasurableSet.univ hi hn hd hb' f
  rw [univ_mask,univ_mask,hw] at h
  exact h


variable {R U : FieldPair} {χ : ℝ → ℝ} {a b h : ℝ}

theorem product_pointwise (hh : 0 < h)
    {r s : Plane → BandData a b}
    (hr : ∀ x, ∀ᵐ E ∂bandMeasure a b, r x E = bandProfile χ R (x,E))
    (hs : ∀ x, ∀ᵐ E ∂bandMeasure a b, s x E = bandProfile χ U (x,E))
    (x y : Plane) :
    inner ℂ (r x) (s y) = (gramScale h:ℂ)*productKernel a b h χ R U x y := by
  rw [L2.inner_def,productKernel,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hr x,hs y] with E h₁ h₂
  rw [h₁,h₂]
  exact profile_inner hh _ _ _ _ _ _

theorem scale_pos (hh : 0 < h) : 0 < gramScale h := by unfold gramScale; positivity

theorem product_continuous (hh : 0 < h)
    (hr : Continuous (bandProfile χ R)) (hu : Continuous (bandProfile χ U))
    (a b : ℝ) : Continuous (Function.uncurry (productKernel a b h χ R U)) := by
  obtain ⟨r,hr'⟩ := band_lift a b hr
  obtain ⟨u,hu'⟩ := band_lift a b hu
  have he : Function.uncurry (productKernel a b h χ R U) =
      fun p : Plane × Plane ↦ (gramScale h:ℂ)⁻¹*inner ℂ (r p.1) (u p.2) := by
    funext p
    rw [product_pointwise hh hr' hu',inv_mul_cancel_left₀
      (Complex.ofReal_ne_zero.mpr (scale_pos hh).ne')]
    rfl
  rw [he]
  exact continuous_const.mul (((band_continuous hr hr').comp continuous_fst).inner
    ((band_continuous hu hu').comp continuous_snd))

theorem diagonal_support {S : Set Plane} (a b h : ℝ) (χ : ℝ → ℝ)
    (hr : ∀ x ∉ S, ∀ E, R.1 E x = 0) :
    supportedPair S (productKernel a b h χ R R) := by
  intro x y h
  rcases h with hx | hy
  · simp [productKernel,densityPair,gram,hr x hx]
  · simp [productKernel,densityPair,gram,hr y hy]

theorem piece_support {S : Set Plane} (h T : ℝ) (a : ℝ → ℝ) {W : Kernel}
    (V : Kernel) (hs : ∀ t, supportedPair S (W t)) :
    supportedPair S (piece h T a W V) := by
  intro x y hxy
  simp [piece,pieceIntegrand,fun t ↦ hs t x y hxy]

#print axioms subtract_kernel
#print axioms univ_mask
#print axioms compact_schur
#print axioms product_pointwise
#print axioms scale_pos
#print axioms product_continuous
#print axioms diagonal_support
#print axioms piece_support

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
