import ScLemma46

/-!
Paper lines 950–960. The real-line bilinear Fourier pairing
has an opposite time in its second factor. No conjugation is
present. The normalization of timeKernel is accounted for
twice before the factor h² is applied.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


def timeTransform (h : ℝ) (f : ℝ → ℂ) (E : ℝ) :=
  ∫ t : ℝ, Complex.exp (((t*E/h:ℝ):ℂ)*Complex.I)*f t

/-- Classical one-dimensional, scaled bilinear Plancherel theorem,
restricted to continuous compactly supported scalar functions.
The Fourier convention is +itE/h, with no input normalizing constant.
Source and library alignment pending. -/
def BilinearPlancherel : Prop :=
  ∀ f g : ℝ → ℂ, Continuous f → HasCompactSupport f → Continuous g →
    HasCompactSupport g → ∀ h : ℝ, 0 < h →
    Integrable (fun E ↦ timeTransform h f E * timeTransform h g E) ∧
    (∫ E, timeTransform h f E * timeTransform h g E) =
      ((2*Real.pi*h:ℝ):ℂ) * ∫ t, f t * g (-t)

def timeRow («ω» : ℝ → ℝ) (W : Kernel) (x y : Plane) (t : ℝ) :=
  («ω» t:ℂ) * W t x y

variable {W V : Kernel} {«ω» : ℝ → ℝ} {h T : ℝ}

theorem time_row_compact (hw : joint W) (hc : Continuous «ω»)
    (hs : ∀ t, t ∉ Icc (-T) T → «ω» t = 0) (x y : Plane) :
    Continuous (timeRow «ω» W x y) ∧ HasCompactSupport (timeRow «ω» W x y) := by
  unfold joint at hw
  constructor
  · exact (Complex.continuous_ofReal.comp hc).mul
      (hw.comp (continuous_id.prodMk (show Continuous (fun _ : ℝ ↦ (x,y))
        from continuous_const)))
  · refine (show IsCompact (Icc (-T) T) from isCompact_Icc).of_isClosed_subset isClosed_closure (closure_minimal ?_ isClosed_Icc)
    intro t ht
    by_contra h
    exact ht (by simp [timeRow,hs t h])

theorem time_row_transform (h E : ℝ) («ω» : ℝ → ℝ) (W : Kernel) (x y : Plane) :
    timeKernel h «ω» W E x y =
      ((2*Real.pi*h:ℝ):ℂ)⁻¹ * timeTransform h (timeRow «ω» W x y) E := by
  simp only [timeKernel,timeTransform,timeRow,mul_assoc]

theorem time_pair_product (pair : BilinearPlancherel) (hh : 0 < h)
    (hw : joint W) (hv : joint V) (hc : Continuous «ω»)
    (hs : ∀ t, t ∉ Icc (-T) T → «ω» t = 0) (he : ∀ t, «ω» (-t) = «ω» t)
    (x y : Plane) :
    Integrable (fun E ↦ timeKernel h «ω» W E x y * timeKernel h «ω» V E x y) ∧
    (h:ℂ)^2 * (∫ E, timeKernel h «ω» W E x y * timeKernel h «ω» V E x y) =
      piece h T (wholeWeight «ω») W V x y := by
  let f := timeRow «ω» W x y
  let g := timeRow «ω» V x y
  let A := ((2*Real.pi*h:ℝ):ℂ)
  obtain ⟨hf,hf'⟩ := time_row_compact hw hc hs x y
  obtain ⟨hg,hg'⟩ := time_row_compact hv hc hs x y
  obtain ⟨hi,hi'⟩ := pair f g hf hf' hg hg' h hh
  have heq (E : ℝ) : timeKernel h «ω» W E x y * timeKernel h «ω» V E x y =
      (A⁻¹)^2 * (timeTransform h f E * timeTransform h g E) := by
    rw [time_row_transform,time_row_transform]
    unfold A f g
    ring
  simp only [heq]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,hi']
  have h0 : ∀ t ∉ Icc (-T) T, f t * g (-t) = 0 := by
    intro t ht
    simp [f,timeRow,hs _ ht]
  have hu : (∫ t, f t*g (-t)) = ∫ t in Icc (-T) T, f t*g (-t) := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ Icc (-T) T
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht,h0 t ht]
  rw [hu,piece,← integral_const_mul,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hp' : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  simp only [f,g,A,timeRow,he,pieceIntegrand,wholeWeight]
  push_cast
  field_simp [hp,hp'] <;> ring

#print axioms time_row_compact
#print axioms time_row_transform
#print axioms time_pair_product

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
