import OpticalEstimate

/-!
Lemma 5.4. Connect positive leading amplitudes to a circular phase error.
All a.e. bounds are relative to ordinary arclength on the period interval.
The leading amplitudes are only constrained away from the zero gap.
-/
noncomputable section
namespace Helmholtz.Simple.PhaseLift
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

theorem real_identity (a b u v k : ℝ) :
    intensity (a:ℂ) (b:ℂ) u v k =
      (a-b)^2 + a*b*(gap (k*(u-v)))^2 := by
  rw [demodulate,gap]
  let z := wave (k*(u-v))
  have hz : z.re^2+z.im^2 = 1 := by
    have h : ‖z‖^2 = 1 := by rw [wave_norm]; norm_num
    rw [Complex.sq_norm,Complex.normSq_apply] at h
    nlinarith
  change ‖(a:ℂ)*z-b‖^2 = (a-b)^2 + a*b*‖z-1‖^2
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  linear_combination (a^2-a*b) * hz

theorem signal_bound {a b u v k m : ℝ} (h : u = v ∨ m ≤ a*b)
    (Z : ℂ) : m * gap (k*(u-v))^2 ≤
      2 * (‖Z‖^2 + ‖Z-channel a b u v k‖^2) := by
  rcases h with h|h
  · have h₀ : gap (k*(u-v)) = 0 := by simp [h,gap,wave]
    rw [h₀,zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity
  have hlo : m * gap (k*(u-v))^2 ≤ intensity a b u v k := by
    rw [real_identity]
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  refine hlo.trans ?_
  let C := channel a b u v k
  have ht : ‖C‖ ≤ ‖Z‖ + ‖Z-C‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le Z (Z-C)
  change ‖C‖^2 ≤ 2 * (‖Z‖^2 + ‖Z-C‖^2)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) ht 2,sq_nonneg (‖Z‖-‖Z-C‖)]

abbrev edgeMeasure (L : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 L)
abbrev Signal := ℝ → ℝ → ℂ

def signalMass (Z : Signal) : Phase := fun x y => ‖Z x y‖^2

def remainder (Z : Signal) (a b u v : Phase) (k : ℝ) : Signal :=
  fun x y => Z x y - channel (a x y) (b x y) (u x y) (v x y) k

def IntegrableBox (L : ℝ) (G : Phase) : Prop :=
  (∀ᵐ x ∂edgeMeasure L, Integrable (G x) (edgeMeasure L)) ∧
    Integrable (fun x => ∫ y, G x y ∂edgeMeasure L) (edgeMeasure L)

theorem mass_bound {F G H : Phase} {m L : ℝ} (hL : 0 ≤ L)
    (hf : Joint F) (hg : IntegrableBox L G) (hh : IntegrableBox L H)
    (hb : ∀ᵐ x ∂edgeMeasure L, ∀ᵐ y ∂edgeMeasure L,
      m * F x y ≤ 2 * (G x y + H x y)) :
    m * boxMass L F ≤ 2 * (boxMass L G + boxMass L H) := by
  have hfi := ((joint_outer hf hL).intervalIntegrable (μ := volume) 0 L)
  have hi : Integrable (fun x => ∫ y, F x y ∂edgeMeasure L) (edgeMeasure L) := by
    simp_rw [intervalIntegral.integral_of_le hL] at hfi
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp hfi
  unfold boxMass
  simp_rw [intervalIntegral.integral_of_le hL]
  rw [← integral_add hg.2 hh.2,← integral_const_mul,← integral_const_mul]
  refine integral_mono_ae (hi.const_mul m) ((hg.2.add hh.2).const_mul 2) ?_
  filter_upwards [hg.1,hh.1,hb] with x hx hy hxy
  have hl := (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp
    ((joint_left hf x).intervalIntegrable (μ := volume) 0 L)
  change m * (∫ y, F x y ∂edgeMeasure L) ≤
    2 * ((∫ y, G x y ∂edgeMeasure L) + ∫ y, H x y ∂edgeMeasure L)
  rw [← integral_add hx hy,← integral_const_mul,← integral_const_mul]
  exact integral_mono_ae (hl.const_mul m) ((hx.add hy).const_mul 2) hxy

theorem observation {a b u v : Phase} {Z : Signal} {k m L : ℝ}
    (hL : 0 ≤ L) (hc : Joint (u-v))
    (hs : IntegrableBox L (signalMass Z))
    (hr : IntegrableBox L (signalMass (remainder Z a b u v k)))
    (hh : ∀ᵐ x ∂edgeMeasure L, ∀ᵐ y ∂edgeMeasure L,
      u x y = v x y ∨ m ≤ a x y * b x y) :
    m * boxMass L (discrepancy (scaled k (u-v))) ≤
      2 * (boxMass L (signalMass Z) + boxMass L (signalMass (remainder Z a b u v k))) := by
  have hsc : Joint (scaled k (u-v)) := continuous_const.mul hc
  apply mass_bound hL (discrepancy_cont hsc) hs hr
  filter_upwards [hh] with x hx
  filter_upwards [hx] with y hxy
  exact signal_bound hxy (Z x y)

#print axioms real_identity
#print axioms signal_bound
#print axioms mass_bound
#print axioms observation
end Helmholtz.Simple.PhaseLift
end
