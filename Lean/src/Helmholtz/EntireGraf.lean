import Mathlib
import Helmholtz.Continuation

/-!
# Entire interior solutions and the Graf truncation estimates

All line numbers below refer to source/main.tex. The ambient spaces are
complex normed spaces. This permits a distribution space distinct from
the L² space and a separate H² space on the smaller ball. The hypotheses
that need a concrete PDE instantiation are spelled out in the statements.
-/

noncomputable section
namespace Helmholtz.Continuation

open MeasureTheory Filter Metric
open scoped Topology

section Time

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Line 618. A time measure supported on [−T,0] is a special case. -/
def timeKernel (z : ℂ) (t : ℝ) := Complex.exp (z * (Complex.I * (t : ℂ)))

def timeTransform (μ : Measure ℝ) (p : ℝ → X) (z : ℂ) : X := by
  letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
  exact ∫ t, timeKernel z t • p t ∂μ

/-- Exponential type, with |Im z| instead of the weaker |z|. -/
theorem kernel_growth {t T : ℝ} (ht : |t| ≤ T) (z : ℂ) :
    ‖timeKernel z t‖ ≤ Real.exp (T * |z.im|) := by
  rw [timeKernel, Complex.norm_exp, Real.exp_le_exp]
  have hr : (z * (Complex.I * (t : ℂ))).re = -t * z.im := by
    simp [Complex.mul_re, Complex.mul_im] <;> ring
  rw [hr]
  exact (le_abs_self _).trans (by
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _))

theorem transform_growth {μ : Measure ℝ} {p : ℝ → X} {T : ℝ}
    (ht : ∀ᵐ t ∂μ, |t| ≤ T) (hp : Integrable p μ) (z : ℂ) :
    ‖timeTransform μ p z‖ ≤ Real.exp (T * |z.im|) * (∫ t, ‖p t‖ ∂μ) := by
  letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
  rw [timeTransform, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hp.norm.const_mul _)
  filter_upwards [ht] with t h
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (kernel_growth h z) (norm_nonneg _)

/-- Lines 618–621. Differentiate the vector-valued Bochner integral.
The dominating function is uniform on the unit ball about each z₀. -/
theorem transform_entire {μ : Measure ℝ} {p : ℝ → X} {T : ℝ}
    (hT : 0 ≤ T) (ht : ∀ᵐ t ∂μ, |t| ≤ T) (hp : Integrable p μ) :
    Differentiable ℂ (timeTransform μ p) := by
  letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
  intro z₀
  let F := fun (z : ℂ) (t : ℝ) => timeKernel z t • p t
  let G := fun (z : ℂ) (t : ℝ) => (timeKernel z t * (Complex.I * (t : ℂ))) • p t
  let A := Real.exp (T * (‖z₀‖ + 1))
  have hm (z : ℂ) : AEStronglyMeasurable (F z) μ := by
    have h : Continuous (timeKernel z) := by unfold timeKernel; fun_prop
    exact h.aestronglyMeasurable.smul hp.aestronglyMeasurable
  have hmg : AEStronglyMeasurable (G z₀) μ := by
    have h : Continuous (fun t : ℝ => timeKernel z₀ t * (Complex.I * (t : ℂ))) := by
      unfold timeKernel
      fun_prop
    exact h.aestronglyMeasurable.smul hp.aestronglyMeasurable
  have hi : Integrable (F z₀) μ := by
    apply (hp.norm.const_mul (Real.exp (T * |z₀.im|))).mono' (hm z₀)
    filter_upwards [ht] with t h
    unfold F
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (kernel_growth h _) (norm_nonneg _)
  have hbound : ∀ᵐ t ∂μ, ∀ z ∈ ball z₀ 1, ‖G z t‖ ≤ A * T * ‖p t‖ := by
    filter_upwards [ht] with t h
    intro z hz
    have hz' : ‖z - z₀‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hz
    have hzz : |z.im| ≤ ‖z₀‖ + 1 := (Complex.abs_im_le_norm z).trans
      (by linarith only [hz', norm_sub_norm_le z z₀])
    have hh : ‖timeKernel z t‖ ≤ A := (kernel_growth h _).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzz hT))
    unfold G
    rw [norm_smul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hh h (abs_nonneg _) (Real.exp_pos _).le)
      (norm_nonneg _)
  have hd : ∀ᵐ t ∂μ, ∀ z ∈ ball z₀ 1, HasDerivAt (fun w => F w t) (G z t) z := by
    refine Eventually.of_forall fun t z _ => ?_
    simpa only [F, G, timeKernel, one_mul] using
      (((hasDerivAt_id' z).mul_const (Complex.I * (t : ℂ))).cexp.smul_const (p t))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun t => A * T * ‖p t‖)
    (ball_mem_nhds z₀ zero_lt_one) (Eventually.of_forall hm) hi hmg hbound
    (hp.norm.const_mul (A * T)) hd
  exact h.2.differentiableAt

#print axioms kernel_growth
#print axioms transform_growth
#print axioms transform_entire
end Time

section Interior

/-- Scalar cost of the interior elliptic estimate in lines 620–622.
The linear factor comes from the time transform, the quadratic factor
from the equation for −Δ. -/
theorem interior_type {u v h r B C D E Z : ℝ}
    (hu : 0 ≤ u) (hh : 0 ≤ h) (hr : 0 ≤ r) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (he : 1 ≤ E)
    (hv : v ≤ E * (C * h)) (hut : u ≤ h + r * v)
    (hei : Z ≤ D * (u + r ^ 2 * (B * u))) :
    Z ≤ D * (1+B) * (1+C) * (1+r)^3 * E * h := by
  have he' := zero_le_one.trans he
  have h1 : u ≤ (1+C) * (1+r) * E * h := by
    calc
      _ ≤ h + r * (E * (C * h)) :=
        hut.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hr))
      _ ≤ E * h + r * (E * (C * h)) :=
        add_le_add (le_mul_of_one_le_left hh he) le_rfl
      _ ≤ _ := by
        linarith only [mul_nonneg hc (mul_nonneg he' hh),
          mul_nonneg hr (mul_nonneg he' hh)]
  have h2 : 1 + r ^ 2 * B ≤ (1+B) * (1+r) ^ 2 := by
    nlinarith only [hb, hr, mul_nonneg hb hr, sq_nonneg r]
  calc
    _ ≤ _ := hei
    _ = D * ((1+r^2*B) * u) := by ring
    _ ≤ D * ((1+B) * (1+r)^2 * ((1+C) * (1+r) * E * h)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 hu (by positivity)) hd
    _ = _ := by ring

variable {D Y X Z Q R : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]

/-- Lemma 3.1, lines 573–623, as a conditional Hilbert-space theorem.

* D is the test space, Y the space-time Hilbert space, X the spatial L²
  space, Q the distribution space on B₇, Z the interior H² space, and R
  the interior L² space. A and A₆ encode −Δ. N and N₆ encode multiplication
  by n. The maps ι and r are the ambient inclusion and restriction.
* J evaluates the terminal time derivative. Hdual represents the data
  in sesquilinear notation. Conjugation of the Riesz vector may be
  included in the map extract. No linearity of extract is needed.
* The PDE hypotheses are the time observability estimate, the passage
  to time slices, the weak equation from testing with exp(izt)ψ and a
  bounded linear elliptic lifting of consistent graph data. These are
  not asserted here for any concrete medium.
* The output constant depends only on the stated bounds, not on H. -/
theorem entire_solution
    (W : D →ₗ[ℂ] Y) (J : D →ₗ[ℂ] X) (H Hdual : X) (extract : Y → ℝ → X)
    (A : X →ₗ[ℂ] Q) (N : X →L[ℂ] X) (ι : X →ₗ[ℂ] Q)
    (r : X →ₗ[ℂ] R) (A₆ N₆ : Z →ₗ[ℂ] R) (L : (X × X) →L[ℂ] Z)
    (μ : Measure ℝ) {T C S B E : ℝ}
    (hT : 0 ≤ T) (ht : ∀ᵐ t ∂μ, |t| ≤ T)
    (hc : 0 ≤ C) (hs : 0 ≤ S) (hb : 0 ≤ B) (he : 0 ≤ E)
    (harmonic : A H = 0) (hdual : ‖Hdual‖ ≤ ‖H‖)
    (terminal : ∀ φ, ‖J φ‖ ≤ C * ‖W φ‖)
    (slices : ∀ p : Y, Integrable (extract p) μ ∧
      (∫ t, ‖extract p t‖ ∂μ) ≤ S * ‖p‖)
    (weak : ∀ p : Y, (∀ φ, inner ℂ p (W φ) = inner ℂ Hdual (J φ)) →
      ∀ z : ℂ, A (timeTransform μ (extract p) z) -
        z ^ 2 • ι (N (timeTransform μ (extract p) z)) = (Complex.I * z) • ι (N H))
    (coefficient : ∀ x, ‖N x‖ ≤ B * ‖x‖)
    (interior : ∀ x y, A x = ι y →
      A₆ (L (x,y)) = r y ∧ N₆ (L (x,y)) = r (N x) ∧ ‖L (x,y)‖ ≤ E * (‖x‖ + ‖y‖)) :
    ∃ U : ℂ → Z, Differentiable ℂ U ∧ U 0 = L (H,0) ∧
      (∀ z : ℂ, A₆ (U z) - z ^ 2 • N₆ (U z) = 0) ∧
      ∀ z : ℂ, ‖U z‖ ≤ E * (1+B) * (1+S*C) * (1+‖z‖)^3 *
        Real.exp (T * |z.im|) * ‖H‖ := by
  obtain ⟨p, hp, hpair⟩ := terminal_representation W J Hdual hc terminal
  obtain ⟨hip, hsp⟩ := slices p
  let V := timeTransform μ (extract p)
  let u := fun z : ℂ => H - (Complex.I * z) • V z
  let y := fun z : ℂ => z ^ 2 • N (u z)
  let U := fun z : ℂ => L (u z, y z)
  have hres : u 0 = H ∧ ∀ z : ℂ, A (u z) - z ^ 2 • ι (N (u z)) = 0 :=
    helmholtz_cancellation A (ι.comp N.toLinearMap) H V harmonic (weak p hpair)
  have hgraph (z : ℂ) : A (u z) = ι (y z) := by
    unfold y
    rw [map_smul]
    exact sub_eq_zero.mp (hres.2 z)
  have hv : Differentiable ℂ V := transform_entire hT ht hip
  have hu : Differentiable ℂ u := by unfold u; fun_prop
  have hy : Differentiable ℂ y := by
    have hh : Differentiable ℂ (fun z => N (u z)) := N.differentiable.comp hu
    exact (differentiable_id.pow 2).smul hh
  refine ⟨U, L.differentiable.comp (hu.prodMk hy), ?_, ?_, ?_⟩
  · simp [U, y, hres.1]
  · intro z
    obtain ⟨ha, hn, _⟩ := interior (u z) (y z) (hgraph z)
    unfold U
    rw [ha, hn]
    unfold y
    rw [map_smul, sub_self]
  · intro z
    have hp' := hp.trans (mul_le_mul_of_nonneg_left hdual hc)
    have hslice : (∫ t, ‖extract p t‖ ∂μ) ≤ S * C * ‖H‖ := by
      rw [mul_assoc]
      exact hsp.trans (mul_le_mul_of_nonneg_left hp' hs)
    have hV : ‖V z‖ ≤ Real.exp (T * |z.im|) * (S * C * ‖H‖) :=
      (transform_growth ht hip z).trans (mul_le_mul_of_nonneg_left hslice (Real.exp_pos _).le)
    have hu' : ‖u z‖ ≤ ‖H‖ + ‖z‖ * ‖V z‖ := by
      have h := norm_sub_le H ((Complex.I * z) • V z)
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul] at h
      exact h
    have hy' : ‖y z‖ ≤ ‖z‖ ^ 2 * (B * ‖u z‖) := by
      unfold y
      rw [norm_smul, norm_pow]
      exact mul_le_mul_of_nonneg_left (coefficient _) (sq_nonneg _)
    have hl := (interior (u z) (y z) (hgraph z)).2.2
    have he' := hl.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hy') he)
    exact interior_type (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hb
      (mul_nonneg hs hc) he (Real.one_le_exp (mul_nonneg hT (abs_nonneg z.im))) hV hu' he'

#print axioms interior_type
#print axioms entire_solution
end Interior

/-- The ratio on line 649 is strictly below one already from e < 3. -/
def grafRatio : ℝ := 9 * Real.exp 1 / 8 * (1 / 32 + 1 / 4)

theorem grafRatio_bounds : 0 < grafRatio ∧ grafRatio < 1 := by
  unfold grafRatio
  exact ⟨by positivity, by linarith only [Real.exp_one_lt_three]⟩

def grafDecay := -(Real.log grafRatio) / 2

theorem grafDecay_pos : 0 < grafDecay := by
  exact div_pos (neg_pos.mpr (Real.log_neg grafRatio_bounds.1 grafRatio_bounds.2))
    (by norm_num)

/-- A polynomial of any fixed degree is absorbed by *half* the geometric
decay. The constant is explicit and does not depend on k or N. -/
def polynomialCost (d : ℕ) := (d.factorial : ℝ) * Real.exp grafDecay / grafDecay ^ d

theorem polynomial_absorption (d N : ℕ) {k : ℝ} (hk : 0 ≤ k) (hN : k ≤ (N : ℝ)) :
    (1+k)^d * grafRatio ^ N ≤ polynomialCost d * Real.exp (-(grafDecay * N)) := by
  have hc := grafDecay_pos
  have hpow : grafRatio ^ N = Real.exp (-(2 * grafDecay * N)) := by
    rw [show -(2 * grafDecay * N) = (N : ℝ) * Real.log grafRatio by
      unfold grafDecay; ring, Real.exp_nat_mul, Real.exp_log grafRatio_bounds.1]
  have hp := Real.pow_div_factorial_le_exp (grafDecay * (1+k)) (by positivity) d
  have hfac : 0 < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hpoly : (1+k)^d ≤ (d.factorial : ℝ) / grafDecay^d *
      Real.exp (grafDecay * (1+(N:ℝ))) := by
    have h1 := hp.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hN) hc.le))
    rw [mul_pow, div_le_iff₀ hfac] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc d)]
    linarith only [h1]
  rw [hpow]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-(2 * grafDecay * N))).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add,
        show grafDecay * (1+(N:ℝ)) + -(2 * grafDecay * N) =
          grafDecay + -(grafDecay * N) by ring, Real.exp_add, polynomialCost]
      ring

/-- Sum the actual tail series, including summability. Index zero in
the series corresponds to order N+1 in the expansion. -/
theorem geometric_tail {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    (tail : ℕ → X) (N : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ i, ‖tail i‖ ≤ A * grafRatio ^ (N+1+i)) :
    Summable tail ∧ ‖∑' i, tail i‖ ≤ A * (1-grafRatio)⁻¹ * grafRatio ^ N := by
  obtain ⟨hq, hq1⟩ := grafRatio_bounds
  have major : ∀ i, ‖tail i‖ ≤ A * grafRatio ^ (N+1) * grafRatio ^ i := by
    intro i
    rw [mul_assoc, ← pow_add]
    exact h i
  have series := (hasSum_geometric_of_lt_one hq.le hq1).mul_left (A * grafRatio ^ (N+1))
  refine ⟨Summable.of_norm_bounded series.summable major, ?_⟩
  calc
    _ ≤ _ := tsum_of_norm_bounded series major
    _ = A * (1-grafRatio)⁻¹ * grafRatio ^ N * grafRatio := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_of_le_one_right (by
      have hr := sub_pos.mpr hq1
      positivity) hq1.le

#print axioms grafRatio_bounds
#print axioms grafDecay_pos
#print axioms polynomial_absorption
#print axioms geometric_tail

end Helmholtz.Continuation
end
