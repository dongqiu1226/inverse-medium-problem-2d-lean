import CircularArclength

/-!
Lemmas 5.2 and 5.4. Separate the leading carrier, the computed imaginary
correction and the residual of the actual normalized measurement.
The second-order residual is defined by subtraction. No phase estimate
is assumed. Diagonal data may be cut off where both lengths coincide.
-/
noncomputable section
namespace Helmholtz.Simple.CircularData
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real
open Helmholtz.Simple.PhaseLift
open scoped ComplexConjugate

def principal (A B u v : Phase) (k : ℝ) : Signal :=
  fun x y => channel (A x y) (B x y) (u x y) (v x y) k

def twoTerm (A B C D u v : Phase) (k : ℝ) : Signal :=
  fun x y => principal A B u v k x y + Complex.I / (k:ℂ) * principal C D u v k x y

def energyRemainder (Z : Signal) (A B C D u v : Phase) (k : ℝ) : Phase :=
  fun x y => ‖Z x y - twoTerm A B C D u v k x y‖^2 +
    (k^2)⁻¹ * ‖principal C D u v k x y‖^2

theorem two_term_field (j j' : OpticalWKB.Field)
    (d d' : OpticalWKB.Field) (s t θ φ k : ℝ) :
    OpticalWKB.field k (OpticalWKB.leading j) d s θ -
    OpticalWKB.field k (OpticalWKB.leading j') d' t φ =
    channel (OpticalWKB.leading j s θ) (OpticalWKB.leading j' t φ) s t k +
      Complex.I / (k:ℂ) * channel (d s θ) (d' t φ) s t k := by
  unfold OpticalWKB.field OpticalWKB.combine OpticalWKB.carrier channel
  ring

theorem leading_lower {j j' : OpticalWKB.Field} {s t θ φ J : ℝ}
    (hs : 0 < j s θ) (ht : 0 < j' t φ) (hu : j s θ ≤ J) (hv : j' t φ ≤ J) :
    J⁻¹ ≤ OpticalWKB.leading j s θ * OpticalWKB.leading j' t φ := by
  have hJ := hs.trans_le hu
  rw [OpticalWKB.leading,OpticalWKB.leading,← mul_inv]
  rw [← one_div,← one_div]
  refine one_div_le_one_div_of_le
    (mul_pos (Real.sqrt_pos.mpr hs) (Real.sqrt_pos.mpr ht)) ?_
  have hh := mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hv)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rwa [← pow_two,Real.sq_sqrt hJ.le] at hh

theorem remainder_bound (Z : Signal) (A B C D u v : Phase) (k x y : ℝ) :
    ‖remainder Z A B u v k x y‖^2 ≤ 2 * energyRemainder Z A B C D u v k x y := by
  let e := Z x y - twoTerm A B C D u v k x y
  let q := Complex.I/(k:ℂ) * principal C D u v k x y
  have he : remainder Z A B u v k x y = e+q := by
    unfold remainder e q twoTerm principal
    ring
  have hq : ‖q‖^2 = (k^2)⁻¹ * ‖principal C D u v k x y‖^2 := by
    unfold q
    rw [norm_mul,norm_div,Complex.norm_I,Complex.norm_real,
      Real.norm_eq_abs,mul_pow,div_pow,one_pow,sq_abs,one_div]
  rw [he,energyRemainder,← hq]
  change ‖e+q‖^2 ≤ 2 * (‖e‖^2+‖q‖^2)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le e q) 2,
    sq_nonneg (‖e‖-‖q‖)]

theorem double_mass {L : ℝ} {G : Phase} (hg : IntegrableBox L G) :
    IntegrableBox L (fun x y => 2 * G x y) := by
  refine ⟨?_,?_⟩
  · filter_upwards [hg.1] with x hx
    exact hx.const_mul _
  · simp_rw [integral_const_mul]
    exact hg.2.const_mul _

theorem measured_phase {b k : ℝ} (hb : 0 < b) (hk : 0 < k)
    {Z : Signal} (hz : Continuous (Function.uncurry Z))
    {A B C D u v : Phase} (hc : Joint (u-v))
    (hr : IntegrableBox (boundaryLength b)
      (energyRemainder (normalize b k Z) A B C D u v k))
    {m : ℝ} (ha : ∀ᵐ x ∂edgeMeasure (boundaryLength b),
      ∀ᵐ y ∂edgeMeasure (boundaryLength b), u x y = v x y ∨ m ≤ A x y * B x y) :
    m * boxMass (boundaryLength b) (discrepancy (scaled k (u-v))) ≤
      2 * (8*π*b^2 * (k*areaEnergy Z) + 2 * boxMass (boundaryLength b)
        (energyRemainder (normalize b k Z) A B C D u v k)) := by
  have hl : 0 ≤ boundaryLength b := mul_nonneg hb.le period_pos.le
  have hsc : Joint (scaled k (u-v)) := continuous_const.mul hc
  rw [← normalized_energy hb hk hz,← PhaseLift.box_scale (energyRemainder (normalize b k Z) A B C D u v k) 2]
  refine mass_bound hl (discrepancy_cont hsc) (normalized_mem hb hz) (double_mass hr) ?_
  filter_upwards [ha] with x hx
  filter_upwards [hx] with y hy
  refine (signal_bound hy (normalize b k Z x y)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (remainder_bound (normalize b k Z) A B C D u v k x y)) (by norm_num)

#print axioms two_term_field
#print axioms leading_lower
#print axioms remainder_bound
#print axioms double_mass
#print axioms measured_phase
end Helmholtz.Simple.CircularData
end
