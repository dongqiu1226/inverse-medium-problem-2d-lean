import BandMeasurement

/-!
Lemma 5.4 and the simple-metric optical estimate. Obtain simultaneous
control of all effective frequencies from one continuous band integral,
then choose the effective frequency and the interpolation scales.
All amplitudes and both travel times are fixed across the window.
-/
noncomputable section
namespace Helmholtz.Simple.OpticalEstimate
open Helmholtz.Data MeasureTheory Set Metric Filter
open Helmholtz.Simple.OpticalComparison Helmholtz.Simple.CircularData
open Helmholtz.Simple.ContinuousBand
open scoped Topology ContDiff Real

theorem optical_window {b : ℝ} (hb : 1 < b)
    {d a : Medium} {η γ : OpticalComparison.Rays}
    {q p : OpticalComparison.Boundary}
    (hd : Minimizing b d η) (ha : Minimizing b a γ)
    (hj' : Joint η) (hj : Joint γ)
    (hq : Incoming b (travel d η) q)
    (hp : Incoming b (travel a γ) p)
    (hs' : Santalo b d η q) (hs : Santalo b a γ p)
    (hz : FlatDiagonal b (gap d a η γ))
    {M : ℝ} (hc : PhaseLift.Regular (gap d a η γ) M)
    (hpx : ∀ y, Function.Periodic (fun x => gap d a η γ x y)
      (period b))
    (hpy : ∀ x, Function.Periodic (gap d a η γ x)
      (period b))
    (hz' : ∀ y ∈ Icc (0:ℝ) (period b), gap d a η γ y y = 0)
    (hM : 0 ≤ M)
    {k₀ K m ε : ℝ} (hk : 0 < K) (hm : 0 < m)
    {A B : PhaseLift.Phase}
    (hA : ∀ᵐ z ∂endpoints (boundaryLength b),
      travel d η z.1 z.2 = travel a γ z.1 z.2 ∨ m ≤ |A z.1 z.2|)
    (hi : Integrable (Function.uncurry (spectrum A B (travel d η) (travel a γ)))
      ((endpoints (boundaryLength b)).prod (window k₀ K)))
    (he : squareCost k₀ K (boundaryLength b) m (spectrum A B (travel d η) (travel a γ)) ≤ ε)
    (hsmall : 3844000*ε ≤ (period b)^2) :
    (2/π)^8 * (2*π*‖opticalL2 d b - opticalL2 a b‖^2)^5 ≤
      97^5 * (period b)^2 * (M+1)^2 * ε^4 * ((K⁻¹)^8 + transition M ε) := by
  have hper : 0 < boundaryLength b := mul_pos (zero_lt_one.trans hb) period_pos
  have hL : 0 < period b := by rwa [← perimeter]
  have hu : PhaseLift.Joint (travel d η - travel a γ) := hc.1.continuous
  have hB := band_estimate hk hper.le hm hu hA hi
  refine window_algebra hk hM hL (by positivity) hsmall ?_
  intro k hk₀ hk₁ r hr hrL hr₅ hsml h hh hbalance
  have hp' := (hB k hk₀ hk₁).trans he
  rw [perimeter] at hp'
  have hw₅ : |k| * (M+1)*(2*r)^5 ≤ 1/2 := by rwa [abs_of_pos hk₀]
  exact optical_balanced hb hd ha hj' hj hq hp hs' hs hz (relax hc) hpx hpy hz'
    (by positivity) hk₀ hr hrL hw₅
    ((mul_le_mul_of_nonneg_left hp' (by norm_num : (0:ℝ) ≤ 76880)).trans_lt hsml)
    hh (hp'.trans hbalance)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem multifrequency_estimate (T : ℝ → Response E)
    {V : ℝ → ℤ → E} {H : ℝ → ℤ → ℂ} {source g f : ℝ → ℝ → E}
    {N : ℝ → ℕ} {b k₀ K C m : ℝ}
    (hb : 1 < b) (h₀ : 0 ≤ k₀) (hk : 0 < K) (hm : 0 < m)
    {d a : Medium} {η γ : OpticalComparison.Rays}
    {q p : OpticalComparison.Boundary}
    (hd : Minimizing b d η) (ha : Minimizing b a γ)
    (hj' : Joint η) (hj : Joint γ)
    (hq : Incoming b (travel d η) q)
    (hp : Incoming b (travel a γ) p)
    (hs' : Santalo b d η q) (hs : Santalo b a γ p)
    (hz : FlatDiagonal b (gap d a η γ))
    {M : ℝ} (hc : PhaseLift.Regular (gap d a η γ) M)
    (hpx : ∀ y, Function.Periodic (fun x => gap d a η γ x y)
      (period b))
    (hpy : ∀ x, Function.Periodic (gap d a η γ x)
      (period b))
    (hz' : ∀ y ∈ Icc (0:ℝ) (period b), gap d a η γ y y = 0)
    (hM : 0 ≤ M)
    {A B R S : PhaseLift.Phase}
    (hA : ∀ᵐ z ∂endpoints (boundaryLength b),
      travel d η z.1 z.2 = travel a γ z.1 z.2 ∨ m ≤ |A z.1 z.2|)
    (hi : Integrable (Function.uncurry (spectrum A B (travel d η) (travel a γ)))
      ((endpoints (boundaryLength b)).prod (window k₀ K)))
    (hw : Integrable (windowBudget T source g f V H N b C A B R S
      (travel d η) (travel a γ)) (window k₀ K))
    (h : ∀ᵐ k ∂window k₀ K, Expansion (source k) (pointMode (H k) (V k)) ∧
      Expansion (g k) (planeMode (-Complex.I) (V k)) ∧
      Expansion (f k) (planeMode Complex.I (V k)) ∧
      (∀ i : ℤ, i.natAbs ≤ N k → k*‖H k i‖^2 ≤ C) ∧
      PhaseLift.IntegrableBox (boundaryLength b) (energyRemainder
        (normalize b k (measurement (T k) (source k) (source k) 1))
        A B R S (travel d η) (travel a γ) k)) :
    let ε := 32*π^2 * (∫ k, windowBudget T source g f V H N b C A B R S
      (travel d η) (travel a γ) k ∂window k₀ K) / (K*m^2)
    3844000*ε ≤ (period b)^2 →
    (2/π)^8 * (2*π*‖opticalL2 d b - opticalL2 a b‖^2)^5 ≤
      97^5 * (period b)^2 * (M+1)^2 * ε^4 * ((K⁻¹)^8 + transition M ε) := by
  dsimp only
  intro hsmall
  refine optical_window hb hd ha hj' hj hq hp hs' hs hz hc hpx hpy hz' hM hk hm
    hA hi ?_ hsmall
  have h₁ := measured_window T (zero_lt_one.trans hb) h₀ hi hw h
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (by positivity)

#print axioms optical_window
#print axioms multifrequency_estimate
end Helmholtz.Simple.OpticalEstimate
end
