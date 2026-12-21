import CnEnvelope

/-!
Appendix A, lines 2660–2677. Sobolev energy uses (1+|ξ|²)^(5/2). The B inputs below apply to arbitrary test functions or compactly supported continuous functions. The angular-frequency factors are fixed by the Fourier convention in CnPartial.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace

def route (v : Plane) (f : Fn) : Fn := fun p ↦ fderiv ℝ f p v
def smooth (ρ w : Fn) (ε : ℝ) : Fn :=
  fun p ↦ ∫ z : Plane, ρ z * w (p-ε • z)
def symbol (v : Plane) (O : Frame) (ξ η : ℝ) : ℂ :=
  Complex.I * ((2*π*inner ℝ v (point O ξ η) : ℝ) : ℂ)
def radial (ξ η : ℝ) := 1+ξ^2+η^2
def energy5 (O : Frame) (w : Fn) (η ξ : ℝ) :=
  Real.sqrt (radial ξ η) * (radial ξ η)^2 * ‖total O w ξ η‖^2
def Hfive (w : Fn) (M : ℝ) : Prop :=
  ∀ O : Frame, Integrable (Function.uncurry (energy5 O w)) (volume.prod volume) ∧
    (∫ p : ℝ × ℝ, energy5 O w p.1 p.2 ∂(volume.prod volume)) ≤ M^2

def Differentiation : Prop :=
  ∀ f : Fn, test f → ∀ (v : Plane) (O : Frame) (ξ η : ℝ),
    total O (route v f) ξ η = symbol v O ξ η * total O f ξ η

def Convolution : Prop :=
  ∀ f ρ : Fn, Continuous f → HasCompactSupport f → test ρ →
    ∀ ε : ℝ, 0 < ε → test (smooth ρ f ε) ∧ ∀ (O : Frame) (ξ η : ℝ),
      total O (smooth ρ f ε) ξ η = total O ρ (ε*ξ) (ε*η) * total O f ξ η

structure Bump (ρ : Fn) : Prop where
  smooth : test ρ
  positive : ∀ p, 0 ≤ ρ p
  support : ∀ p, 1 < ‖p‖ → ρ p = 0
  radial : ∀ (O : Frame) (p : Plane), ρ (O p) = ρ p
  mass : (∫ p : Plane, ρ p) = 1

theorem test_route {f : Fn} (h : test f) (v : Plane) : test (route v f) := by
  have hg : ContDiff ℝ ∞ (fderiv ℝ f) := h.1.fderiv_right (by simp)
  refine ⟨hg.clm_apply contDiff_const,?_⟩
  refine h.2.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport f))
  intro x hx
  by_contra hs
  have hi := (isClosed_tsupport f).isOpen_compl.mem_nhds hs
  have he : f =ᶠ[𝓝 x] (fun _ ↦ 0) := by
    filter_upwards [hi] with y hy
    exact Classical.byContradiction (fun h' ↦ hy (subset_closure (show y ∈ Function.support f from h')))
  exact hx (by simp [route,he.fderiv_eq])

theorem Hfive.slices {w : Fn} {M : ℝ} (h : Hfive w M) (O : Frame) :
    (∀ᵐ η : ℝ, Integrable (energy5 O w η)) ∧
    Integrable (fun η ↦ ∫ ξ, energy5 O w η ξ) ∧
    (∫ η, ∫ ξ, energy5 O w η ξ) ≤ M^2 := by
  obtain ⟨hi,hb⟩ := h O
  have hc := (integrable_prod_iff hi.aestronglyMeasurable).mp hi
  have hn (η ξ : ℝ) : ‖energy5 O w η ξ‖ = energy5 O w η ξ := by
    rw [Real.norm_eq_abs,abs_of_nonneg]
    unfold energy5
    positivity
  have h₂ : Integrable (fun η ↦ ∫ ξ, ‖energy5 O w η ξ‖) := hc.2
  simp_rw [hn] at h₂
  refine ⟨hc.1,h₂,?_⟩
  erw [integral_prod _ hi] at hb
  exact hb

theorem symbol_norm {v : Plane} (hv : ‖v‖ ≤ 1) (O : Frame) (ξ η : ℝ) :
    ‖symbol v O ξ η‖ ≤ (2*π)*Real.sqrt (radial ξ η) := by
  rw [symbol,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by positivity : 0 < 2*π)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_real_inner_le_norm _ _).trans ?_
  apply (mul_le_of_le_one_left (norm_nonneg _) hv).trans
  apply Real.le_sqrt_of_sq_le
  rw [point_norm,radial]
  linarith

theorem Bump.same {ρ : Fn} (h : Bump ρ) (O : Frame) :
    total O ρ = total (LinearIsometryEquiv.refl ℝ Plane) ρ := by
  have he : slice O ρ = slice (LinearIsometryEquiv.refl ℝ Plane) ρ := by
    funext x y
    simp only [slice,point,h.radial]
  funext ξ η
  simp only [total,vertical,he]

theorem Bump.decay_all {ρ : Fn} (h : Bump ρ) (hS : PartialSchwartz) :
    ∃ K : ℝ, 0 < K ∧ ∀ (O : Frame) (ξ η : ℝ), (1+|η|)*‖total O ρ ξ η‖ ≤ K := by
  let e := LinearIsometryEquiv.refl ℝ Plane
  obtain ⟨C,hC,hu⟩ := (hS ρ h.smooth e).bound
  have hd : 0 ≤ ∫ x, decay x := integral_nonneg (fun x ↦ (decay_pos x).le)
  refine ⟨1+2*C*(∫ x, decay x),by positivity,?_⟩
  intro O ξ η
  rw [h.same O]
  have he : ‖total e ρ ξ η‖ ≤ (C*(∫ x, decay x))*decay η := by
    rw [← integral_const_mul,← integral_mul_const]
    apply norm_integral_le_of_norm_le ((decay_integrable.const_mul C).mul_const (decay η))
    filter_upwards with x
    rw [norm_mul,char_norm,one_mul]
    exact (hu x η).1
  have hp : (1+|η|)*decay η ≤ 2 := by
    rw [decay,← div_eq_mul_inv,div_le_iff₀ (by positivity : 0 < 1+η^2)]
    nlinarith [sq_nonneg (|η|-1),sq_abs η]
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+|η|)).trans
  nlinarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg hC.le hd),(zero_le_one : (0:ℝ) ≤ 1)]

#print axioms test_route
#print axioms Hfive.slices
#print axioms symbol_norm
#print axioms Bump.same
#print axioms Bump.decay_all

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
