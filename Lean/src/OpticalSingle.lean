import OpticalScales

/-!
Lemmas 5.1–5.4. Eliminate both auxiliary scales in the optical estimate.
The fifth-power form retains the 4/5 exponent with no division by the
measurement error. Here ε includes the point-source remainder and is
not identified with the measured data alone.
-/
noncomputable section
namespace Helmholtz.Simple.OpticalEstimate
open Helmholtz.Data MeasureTheory Set Metric Filter
open Helmholtz.Simple.OpticalComparison Helmholtz.Simple.CircularData
open scoped Topology ContDiff Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]


theorem relax {p : PhaseLift.Phase} {M : ℝ} (hc : PhaseLift.Regular p M) :
    PhaseLift.Regular p (M+1) := by
  refine ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,?_⟩
  intro x y
  exact (hc.2.2.2.2 x y).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem single_frequency_estimate (T : Response E)
    {V : ℤ → E} {H : ℤ → ℂ} {source g f : ℝ → E}
    (hsource : Expansion source (pointMode H V))
    (hg : Expansion g (planeMode (-Complex.I) V))
    (hf : Expansion f (planeMode Complex.I V))
    {b k C m : ℝ} (hb : 1 < b) (hk : 0 < k) (hm : 0 < m)
    {N : ℕ} (hL : ∀ i : ℤ, i.natAbs ≤ N → k*‖H i‖^2 ≤ C)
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
    (hR : PhaseLift.IntegrableBox (boundaryLength b) (energyRemainder
      (normalize b k (measurement T source source 1)) A B R S
      (travel d η) (travel a γ) k))
    (hA : ∀ᵐ x ∂PhaseLift.edgeMeasure (boundaryLength b), ∀ᵐ y ∂PhaseLift.edgeMeasure (boundaryLength b),
      travel d η x y = travel a γ x y ∨
        m ≤ A x y * B x y) :
    let ε := cost T source g f (pointMode H V) b k C m N A B R S
      (travel d η) (travel a γ)
    (76880*ε)^5 * radiusCost (period b) (M+1) k ^ 2 < 1 →
      (2*k/π)^8 * (2*π*‖opticalL2 d b - opticalL2 a b‖^2)^5 ≤
        97^5 * (period b)^2 * (M+1)^2 * ε^4 := by
  have hper : 0 < period b := by
    rw [← perimeter]
    exact mul_pos (zero_lt_one.trans hb) period_pos
  dsimp only
  intro he
  refine optimized hper hM hk (by positivity) he ?_
  intro r hr hrL hr₅ hsmall h hh hbalance
  exact medium_from_data T hsource hg hf hb hk hm hL hd ha hj' hj hq hp hs' hs hz
    (relax hc) hpx hpy hz' (by positivity) hr hrL hr₅ hR hA hh hsmall hbalance

#print axioms relax
#print axioms single_frequency_estimate
end Helmholtz.Simple.OpticalEstimate
end
