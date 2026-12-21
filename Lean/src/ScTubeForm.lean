import ScTubeEnergy
import ScTubeNest

/-!
Lemma 4.2, lines 866–872. Localize the derivative of the
squared L² norm on both sides from one-sided factor estimates.
The localized commutator error and the sharp Gårding loss hit
the next cutoff, not the full initial norm.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


def production (A L : Op) (x : Signal) := 2*inner ℝ (A x) (L x)

theorem energy_op_bound {A : Op} {K : ℝ} (hA : ‖A‖ ≤ K) (x : Signal) :
    ‖A x‖ ≤ K * ‖x‖ :=
  (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))

theorem inner_upper (u v : Signal) : inner ℝ u v ≤ ‖u‖ * ‖v‖ :=
  (le_abs_self _).trans (abs_real_inner_le_norm _ _)

theorem quadratic_upper (A : Op) (x : Signal) :
    (inner ℂ x (A x)).re ≤ ‖A‖ * ‖x‖^2 := by
  calc
    _ ≤ ‖inner ℂ x (A x)‖ := Complex.re_le_norm _
    _ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A‖*‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

variable {A L N D P : Op} {K τ η : ℝ}

/-- Cost of localizing A and L on their input sides. Taking the
real part simultaneously localizes the adjoint factors. -/
theorem production_local (hA : ‖A‖ ≤ K) (hL : ‖L‖ ≤ K) (hN : ‖N‖ ≤ K)
    (ha : ‖A - A.comp N‖ ≤ η) (hl : ‖L - L.comp N‖ ≤ η) (x : Signal) :
    production A L x ≤ production A L (N x) + 2*K*(1+K)*η*‖x‖^2 := by
  have hk := (norm_nonneg _).trans hA
  have he := (norm_nonneg _).trans ha
  have ua : ‖A x-A (N x)‖ ≤ η * ‖x‖ := energy_op_bound ha x
  have ul : ‖L x-L (N x)‖ ≤ η * ‖x‖ := energy_op_bound hl x
  have u := (inner_upper _ _).trans
    (mul_le_mul ua (energy_op_bound hL x) (norm_nonneg _) (by positivity))
  have t : ‖A (N x)‖ ≤ K*(K*‖x‖) :=
    (energy_op_bound hA _).trans (mul_le_mul_of_nonneg_left (energy_op_bound hN x) hk)
  have v := (inner_upper _ _).trans
    (mul_le_mul t ul (norm_nonneg _) (by positivity))
  rw [inner_sub_left] at u
  rw [inner_sub_right] at v
  unfold production
  linarith

/-- Error in the instantaneous velocity L, the first symbolic
product and the sharp lower bound. These have separate inputs. -/
theorem production_main (hA : ‖A‖ ≤ K)
    (he : ‖L-D‖ ≤ K*τ) (hs : ‖normProduction A D - P‖ ≤ K*τ)
    (hg : ∀ x : Signal, (inner ℂ x (P x)).re ≤ K*τ*‖x‖^2) (x : Signal) :
    production A L x ≤ 2*K*(1+K)*τ*‖x‖^2 := by
  have hk := (norm_nonneg _).trans hA
  have h : ‖L x - D x‖ ≤ K*τ*‖x‖ := energy_op_bound he x
  have hu := (inner_upper _ _).trans
    (mul_le_mul (energy_op_bound hA x) h (norm_nonneg _) (by positivity))
  rw [inner_sub_right] at hu
  have hv := (quadratic_upper (normProduction A D-P) x).trans
    (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re,production_value] at hv
  unfold production
  linarith [hg x]

/-- Lower-bound convention for the classical sharp Gårding
inequality with semiclassical parameter τ. The symbol domain
and its uniform seminorms must be supplied before applying it. -/
def SharpLower {V : Type*} (eligible : (V → ℝ) → Prop)
    (quant : (V → ℝ) → Op) (K τ : ℝ) : Prop :=
  ∀ a, eligible a → (∀ z, 0 ≤ a z) →
    ∀ x : Signal, -(K*τ*‖x‖^2) ≤ (inner ℂ x (quant a x)).re

theorem sharp_upper {V : Type*} {eligible : (V → ℝ) → Prop}
    {quant : (V → ℝ) → Op} (hg : SharpLower eligible quant K τ)
    {a : V → ℝ} (ha : eligible (-a)) (hq : quant (-a) = -P)
    (hs : ∀ z, a z ≤ 0) (x : Signal) :
    (inner ℂ x (P x)).re ≤ K*τ*‖x‖^2 := by
  have he := hg _ ha (fun z => neg_nonneg.mpr (hs z)) x
  rw [hq,ContinuousLinearMap.neg_apply,inner_neg_right,Complex.neg_re] at he
  exact neg_le_neg_iff.mp he


theorem tube_differential {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Φ : Coordinates μ} {E : Ω → ℝ} {Λ σ h s : ℝ} {U : ℝ → Op} {Q : Op}
    {G : Graph} (hp : PositiveSA G)
    (rep : ∀ x y, G x y ↔ spectralGraph Φ E x y)
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    {a : ℝ → Op} {b c : Op}
    (ha : HasDerivAt (fun t => (a t).restrictScalars ℝ) (b.restrictScalars ℝ) s)
    (hc : CommutesOnGraph G σ h (a s) c)
    (hA : ‖a s‖ ≤ K) (hL : ‖b+c‖ ≤ K) (hN : ‖N‖ ≤ K)
    (hloc : ‖a s - (a s).comp N‖ ≤ η) (hl : ‖b+c - (b+c).comp N‖ ≤ η)
    (he : ‖b+c-D‖ ≤ K*τ) (hs : ‖normProduction (a s) D - P‖ ≤ K*τ)
    (hg : ∀ x : Signal, (inner ℂ x (P x)).re ≤ K*τ*‖x‖^2)
    {f : Signal} (hf : InBand Φ E Λ f) :
    ∃ v : ℝ, HasDerivAt (fun t => ‖a t (U t f)‖^2) v s ∧
      v ≤ 2*K*(1+K)*τ*‖N (U s f)‖^2 + 2*K*(1+K)*η*‖f‖^2 := by
  refine ⟨_,band_production hp rep ev clip hΛ ha hc hf,?_⟩
  rw [production_value]
  have hu := production_local hA hL hN hloc hl (U s f)
  rw [phase_preserves_norm ev] at hu
  exact hu.trans (add_le_add (production_main hA he hs hg _) le_rfl)

theorem tube_garding {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {eligible : (V → ℝ) → Prop} {quant : (V → ℝ) → Op}
    {a : ℝ → ℝ} {r ε T s θ : ℝ} {Y : V → V} {b v : V}
    (ha : TubeCutoff θ a) (hθ : θ < 1/2)
    (hr : 0 < r) (hε : 0 ≤ ε) (hs : s ≤ T)
    (hv : ∀ z, ‖tubeOffset b v T s z‖ ≤ tubeRadius r ε T s → ‖Y z - v‖ ≤ ε)
    (hg : SharpLower eligible quant K τ)
    (helig : eligible (-(transport Y (moving a r ε T b v) s)))
    (hq : quant (-(transport Y (moving a r ε T b v) s)) = -P) :
    ∀ x : Signal, (inner ℂ x (P x)).re ≤ K*τ*‖x‖^2 :=
  sharp_upper hg helig hq (cutoff_transport ha hθ hr hε hs b v Y hv)

#print axioms energy_op_bound
#print axioms inner_upper
#print axioms quadratic_upper
#print axioms production_local
#print axioms production_main
#print axioms sharp_upper
#print axioms tube_differential
#print axioms tube_garding

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
