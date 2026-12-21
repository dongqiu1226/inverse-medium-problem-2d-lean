import Mathlib

/-!
TeX 2184–2188 and 2220–2230. The dyadic contrast is independent of
the horizontal coordinate throughout the slab over I, including at
large vertical displacements. This fixes ξ between any two visits of
a monotone ray before the smaller-strip confinement argument is used.
-/
noncomputable section
open Set
open scoped Real Topology

namespace Helmholtz.Instability.Strip

def profile («λ₀» y : ℝ) := (Real.cosh («λ₀»*y))⁻¹^2
def cutoffTerm (χ : ℝ → ℝ) («λ₀» v y : ℝ) := χ (y/v) * (profile «λ₀» y - 1)
def width (w : ℝ) (j : ℕ) := w / (2:ℝ)^j
def background (χ ψ : ℝ → ℝ) («λ₀» w : ℝ) (P : ℕ) (x y : ℝ) :=
  1 + χ x / (P:ℝ) *
    ∑ j ∈ Finset.range P, cutoffTerm ψ «λ₀» (width w (j+1)) y

theorem horizontal_slab {χ : ℝ → ℝ} {a b : ℝ} (hχ : ∀ x ∈ Ioo a b, χ x = 1)
    (ψ : ℝ → ℝ) («λ₀» w : ℝ) (P : ℕ) {x : ℝ} (hx : x ∈ Ioo a b) (y : ℝ) :
    HasDerivAt (fun z ↦ background χ ψ «λ₀» w P z y) 0 x := by
  refine (hasDerivAt_const x (background χ ψ «λ₀» w P x y)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
  simp [background,hχ x hx,hχ z hz]

theorem strip_identity {χ ψ : ℝ → ℝ} {a b : ℝ} (hχ : ∀ x ∈ Ioo a b, χ x = 1)
    (hψ : ∀ y : ℝ, |y| ≤ 1 → ψ y = 1) {w : ℝ} (hw : 0 < w)
    («λ₀» : ℝ) {P : ℕ} (hp : 0 < P) {x y : ℝ} (hx : x ∈ Ioo a b)
    (hy : |y| ≤ width w P) : background χ ψ «λ₀» w P x y = profile «λ₀» y := by
  have he (j : ℕ) (hj : j ∈ Finset.range P) :
      cutoffTerm ψ «λ₀» (width w (j+1)) y = profile «λ₀» y - 1 := by
    have hw' : 0 < width w (j+1) := by unfold width; positivity
    rw [cutoffTerm,hψ,one_mul]
    rw [abs_div,abs_of_pos hw',div_le_iff₀ hw',one_mul]
    exact hy.trans (div_le_div_of_nonneg_left hw.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hj)))
  have hP : (P:ℝ) ≠ 0 := by positivity
  rw [background,hχ x hx,Finset.sum_congr rfl he,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]
  field_simp
  <;> ring

theorem profile_derivative («λ₀» y : ℝ) :
    HasDerivAt (profile «λ₀»)
      (-2*«λ₀»*Real.sinh («λ₀»*y) * (Real.cosh («λ₀»*y))⁻¹^3) y := by
  have hc := Real.cosh_pos («λ₀»*y)
  have h := (Real.hasDerivAt_cosh («λ₀»*y)).comp y ((hasDerivAt_id' y).const_mul «λ₀»)
  convert (h.inv hc.ne').pow 2 using 1 <;> try rfl
  simp [Function.comp_def]
  field_simp [hc.ne']
  <;> ring

theorem vertical_strip {χ ψ : ℝ → ℝ} {a b : ℝ} (hχ : ∀ x ∈ Ioo a b, χ x = 1)
    (hψ : ∀ y : ℝ, |y| ≤ 1 → ψ y = 1) {w : ℝ} (hw : 0 < w)
    («λ₀» : ℝ) {P : ℕ} (hp : 0 < P) {x y : ℝ} (hx : x ∈ Ioo a b)
    (hy : |y| < width w P) :
    HasDerivAt (background χ ψ «λ₀» w P x)
      (-2*«λ₀»*Real.sinh («λ₀»*y) * (Real.cosh («λ₀»*y))⁻¹^3) y := by
  refine (profile_derivative «λ₀» y).congr_of_eventuallyEq ?_
  filter_upwards [continuous_abs.continuousAt.eventually (Iio_mem_nhds hy)] with z hz
  exact strip_identity hχ hψ hw «λ₀» hp hx (le_of_lt hz)

theorem separation {δ ξ η n : ℝ} (hd : 0 < δ) (hu : δ < 1/8)
    (h : ξ^2+η^2=n) (hn : 1-δ/2 ≤ n) (hξ : |ξ| ≤ 1-δ) :
    Real.sqrt δ ≤ |η| := by
  have hξ₂ : ξ^2 ≤ (1-δ)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hξ 2
  have hh : δ ≤ η^2 := by nlinarith
  exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq_eq_abs _)

theorem horizontal_gap {δ ξ ζ : ℝ} (hξ : 1-2*δ ≤ ξ) (hζ : -(1-5*δ/2) ≤ ζ) :
    δ/2 ≤ ξ+ζ := by linarith

#print axioms horizontal_slab
#print axioms strip_identity
#print axioms profile_derivative
#print axioms vertical_strip
#print axioms separation
#print axioms horizontal_gap

end Helmholtz.Instability.Strip
end
