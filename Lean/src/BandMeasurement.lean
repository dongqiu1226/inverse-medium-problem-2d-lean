import BandScales

/-!
Lemma 5.4. Frequency integration for actual normalized measurements.
The leading signal is dominated by the measured field and the explicit
two-term residual. The response and number of low modes can both depend
on the continuous frequency.
-/
noncomputable section
namespace Helmholtz.Simple.ContinuousBand
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real
open Helmholtz.Simple.PhaseLift

open Helmholtz.Simple.CircularData

theorem section_bound {L : ℝ} {U : Pair → ℝ} (hu : Integrable U (endpoints L))
    {G H : Phase} (hg : IntegrableBox L G) (hh : IntegrableBox L H)
    (hb : ∀ x y, U (x,y) ≤ 2 * (G x y + 2 * H x y))
    (hl : 0 ≤ L) :
    (∫ z, U z ∂endpoints L) ≤ 2 * (boxMass L G + 2 * boxMass L H) := by
  have hh' := double_mass hh
  rw [← PhaseLift.box_scale H 2,integral_prod _ hu]
  unfold boxMass
  simp_rw [intervalIntegral.integral_of_le hl]
  rw [← integral_add hg.2 hh'.2,← integral_const_mul]
  refine integral_mono_ae hu.integral_prod_left ((hg.2.add hh'.2).const_mul _) ?_
  filter_upwards [hu.prod_right_ae,hg.1,hh'.1] with x hx hy hw
  change (∫ y, U (x,y) ∂edgeMeasure L) ≤
    2 * ((∫ y, G x y ∂edgeMeasure L) + (∫ y, 2 * H x y ∂edgeMeasure L))
  rw [← integral_add hy hw,← integral_const_mul]
  exact integral_mono_ae hx ((hy.add hw).const_mul _)
    (Filter.Eventually.of_forall fun y => hb x y)

theorem principal_bound (Z : Signal) (A B R S u v : Phase) (k x y : ℝ) :
    spectrum A B u v (x,y) k ≤ 2 * (signalMass Z x y +
      2 * energyRemainder Z A B R S u v k x y) := by
  let w := principal A B u v k x y
  have he : ‖w‖ ≤ ‖Z x y‖ + ‖Z x y - w‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (Z x y) (Z x y - w)
  have hr : ‖Z x y-w‖^2 ≤ 2 * energyRemainder Z A B R S u v k x y :=
    remainder_bound Z A B R S u v k x y
  change ‖w‖^2 ≤ 2 * (‖Z x y‖^2 + 2*energyRemainder Z A B R S u v k x y)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) he 2,hr,
    sq_nonneg (‖Z x y‖-‖Z x y-w‖)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem measured_section (T : Response E)
    {V : ℤ → E} {H : ℤ → ℂ} {p g f : ℝ → E}
    (hp : Expansion p (pointMode H V))
    (hg : Expansion g (planeMode (-Complex.I) V))
    (hf : Expansion f (planeMode Complex.I V))
    {b k C : ℝ} (hb : 0 < b) (hk : 0 < k)
    {N : ℕ} (hL : ∀ i : ℤ, i.natAbs ≤ N → k*‖H i‖^2 ≤ C)
    {A B R S u v : Phase}
    (hi : Integrable (fun z => spectrum A B u v z k) (endpoints (boundaryLength b)))
    (hr : IntegrableBox (boundaryLength b)
      (energyRemainder (normalize b k (measurement T p p 1)) A B R S u v k)) :
    (∫ z, spectrum A B u v z k ∂endpoints (boundaryLength b)) ≤
      cost T p g f (pointMode H V) b k C 1 N A B R S u v := by
  have hz := measurement_cont T hp.1 hp.1 1
  have hz' := normalized_mem (k := k) hb hz
  have h := section_bound hi hz' hr
    (principal_bound (normalize b k (measurement T p p 1)) A B R S u v k)
    (mul_nonneg hb.le period_pos.le)
  rw [normalized_energy hb hk hz] at h
  have ht := comparison_continuous T hp hg hf hk hL
  unfold cost
  rw [div_one]
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity)) le_rfl) (by norm_num))

def windowBudget (T : ℝ → Response E) (p g f : ℝ → ℝ → E)
    (V : ℝ → ℤ → E) (H : ℝ → ℤ → ℂ) (N : ℝ → ℕ)
    (b C : ℝ) (A B R S u v : Phase) (k : ℝ) :=
  cost (T k) (p k) (g k) (f k) (pointMode (H k) (V k)) b k C 1 (N k) A B R S u v

theorem measured_window (T : ℝ → Response E)
    {V : ℝ → ℤ → E} {H : ℝ → ℤ → ℂ} {p g f : ℝ → ℝ → E}
    {N : ℝ → ℕ} {b k₀ K C : ℝ} (hb : 0 < b) (h₀ : 0 ≤ k₀)
    {A B R S u v : Phase}
    (hi : Integrable (Function.uncurry (spectrum A B u v))
      ((endpoints (boundaryLength b)).prod (window k₀ K)))
    (hw : Integrable (windowBudget T p g f V H N b C A B R S u v) (window k₀ K))
    (h : ∀ᵐ k ∂window k₀ K, Expansion (p k) (pointMode (H k) (V k)) ∧
      Expansion (g k) (planeMode (-Complex.I) (V k)) ∧
      Expansion (f k) (planeMode Complex.I (V k)) ∧
      (∀ i : ℤ, i.natAbs ≤ N k → k*‖H k i‖^2 ≤ C) ∧
      IntegrableBox (boundaryLength b) (energyRemainder
        (normalize b k (measurement (T k) (p k) (p k) 1)) A B R S u v k)) :
    bandMass k₀ K (boundaryLength b) (spectrum A B u v) ≤
      ∫ k, windowBudget T p g f V H N b C A B R S u v k ∂window k₀ K := by
  refine integral_mono_ae hi.integral_prod_right hw ?_
  filter_upwards [hi.prod_left_ae,h,ae_restrict_mem measurableSet_Ioc] with k hki hk hkw
  obtain ⟨hp,hg,hf,hL,hR⟩ := hk
  exact measured_section (T k) hp hg hf hb (h₀.trans_lt hkw.1) hL hki hR

#print axioms section_bound
#print axioms principal_bound
#print axioms measured_section
#print axioms measured_window
end Helmholtz.Simple.ContinuousBand
end
