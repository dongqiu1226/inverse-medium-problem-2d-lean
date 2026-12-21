import CircularModel

/-!
Lemmas 5.1–5.4, assembled single-frequency implication. All three
contributions to the error budget are evaluated on the same response:
the angular far field, the tail of the source modes and the normalized
point-source remainder. Bounds on that last remainder are still needed.
-/
noncomputable section
namespace Helmholtz.Simple.CircularData
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real
open Helmholtz.Simple.PhaseLift
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def nearBound (T : Response E) (g f : ℝ → E) (W : ℤ → E)
    (k C : ℝ) (N : ℕ) :=
  lowBound C * areaEnergy (measurement T g f (farPrefactor k)) +
    k * responseBound T * (2 * quadraticSum W * highSum N W)

def cost (T : Response E) (p g f : ℝ → E) (W : ℤ → E) (b k C m : ℝ) (N : ℕ)
    (A B R S u v : Phase) :=
  2 * (8*π*b^2 * nearBound T g f W k C N +
    2 * boxMass (boundaryLength b) (energyRemainder
      (normalize b k (measurement T p p 1)) A B R S u v k)) / m

theorem phase_cost (T : Response E)
    {V : ℤ → E} {H : ℤ → ℂ} {p g f : ℝ → E}
    (hp : Expansion p (pointMode H V))
    (hg : Expansion g (planeMode (-Complex.I) V))
    (hf : Expansion f (planeMode Complex.I V))
    {b k C m : ℝ} (hb : 0 < b) (hk : 0 < k) (hm : 0 < m)
    {N : ℕ} (hL : ∀ i : ℤ, i.natAbs ≤ N → k*‖H i‖^2 ≤ C)
    {A B R S u v : Phase} (hc : Joint (u-v))
    (hr : IntegrableBox (boundaryLength b)
      (energyRemainder (normalize b k (measurement T p p 1)) A B R S u v k))
    (ha : ∀ᵐ x ∂edgeMeasure (boundaryLength b), ∀ᵐ y ∂edgeMeasure (boundaryLength b),
      u x y = v x y ∨ m ≤ A x y * B x y) :
    boxMass (boundaryLength b) (discrepancy (scaled k (u-v))) ≤
      cost T p g f (pointMode H V) b k C m N A B R S u v := by
  have hz := measurement_cont T hp.1 hp.1 1
  have he := measured_phase hb hk hz hc hr ha
  have ht := comparison_continuous T hp hg hf hk hL
  unfold cost
  rw [le_div_iff₀ hm,mul_comm _ m]
  exact he.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity)) le_rfl) (by norm_num))

#print axioms phase_cost
end Helmholtz.Simple.CircularData
end

noncomputable section
namespace Helmholtz.Simple.OpticalEstimate
open Helmholtz.Data MeasureTheory Set Metric Filter
open Helmholtz.Simple.OpticalComparison Helmholtz.Simple.CircularData
open scoped Topology ContDiff Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem perimeter (b : ℝ) : boundaryLength b = period b := by
  unfold boundaryLength periodR period
  ring

theorem medium_from_data (T : Response E)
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
    {M r h : ℝ} (hc : PhaseLift.Regular (gap d a η γ) M)
    (hpx : ∀ y, Function.Periodic (fun x => gap d a η γ x y)
      (period b))
    (hpy : ∀ x, Function.Periodic (gap d a η γ x)
      (period b))
    (hz' : ∀ y ∈ Icc (0:ℝ) (period b), gap d a η γ y y = 0)
    (hM : 0 ≤ M) (hr : 0 < r) (hrL : 5*r ≤ period b)
    (hr₅ : |k| * M*(2*r)^5 ≤ 1/2)
    {A B R S : PhaseLift.Phase}
    (hR : PhaseLift.IntegrableBox (boundaryLength b) (energyRemainder
      (normalize b k (measurement T source source 1)) A B R S
      (travel d η) (travel a γ) k))
    (hA : ∀ᵐ x ∂PhaseLift.edgeMeasure (boundaryLength b), ∀ᵐ y ∂PhaseLift.edgeMeasure (boundaryLength b),
      travel d η x y = travel a γ x y ∨
        m ≤ A x y * B x y)
    (hh : 0 < h) :
    let ε := cost T source g f (pointMode H V) b k C m N A B R S
      (travel d η) (travel a γ)
    76880 * ε < r^2 →
    ε ≤ (2*k/π)^2 * ((period b)^2*M^2*h^10) →
    2*π*‖opticalL2 d b - opticalL2 a b‖^2 ≤
      97 * (period b)^2*M^2*h^8 := by
  dsimp only
  intro hsmall hbalance
  have hu : PhaseLift.Joint (travel d η - travel a γ) :=
    hc.1.continuous
  have he := phase_cost T hsource hg hf (zero_lt_one.trans hb) hk hm hL hu hR hA
  rw [perimeter] at he
  exact optical_balanced hb hd ha hj' hj hq hp hs' hs hz hc
    hpx hpy hz' hM hk hr hrL hr₅
    ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 76880)).trans_lt hsmall)
    hh (he.trans hbalance)

#print axioms perimeter
#print axioms medium_from_data
end Helmholtz.Simple.OpticalEstimate
end
