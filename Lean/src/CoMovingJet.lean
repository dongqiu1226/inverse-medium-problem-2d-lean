import CoSignedJets
import ExteriorMotion

/-! Lemma 4.5. Convergence in C¹ on the three-disk extends to moving points
of the plane because each original medium is constant off the unit disk. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Paper.SmoothFamily
open Helmholtz.Concentration
open Helmholtz.Concentration.Virial (flatOutside)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (NearBall LocalPotential)
open Helmholtz.WaveWindow.Control
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

variable {μ : Measure Plane} [IsProbabilityMeasure μ]
    {f : ℕ → Coef} {m : Coef} {D r : ℝ} {s : ℕ → ℝ}
    {x : ℕ → Plane} {z : Plane}

theorem full_near {n : Coef} {ε : ℝ} (he : 0 < ε)
    (hn : flatOutside n 1) (hm : flatOutside m 1) (hc : NearBall m n 3 ε) (y : Plane) :
    dist (n y) (m y) ≤ ε ∧ dist (fderiv ℝ n y) (fderiv ℝ m y) ≤ ε := by
  by_cases hy : ‖y‖ ≤ 3
  · rw [Real.dist_eq,dist_eq_norm]
    exact hc y hy
  have hy' : 1 < ‖y‖ := by linarith
  rw [hn y hy',hm y hy',hn.deriv hy',hm.deriv hy',dist_self,dist_self]
  exact ⟨he.le,he.le⟩

theorem Tends_subseq (hc : TendsOnThree f m) {j : ℕ → ℕ}
    (hj : Tendsto j atTop atTop) : TendsOnThree (f ∘ j) m :=
  fun ε he ↦ hj.eventually (hc ε he)

theorem moving_limit {F : Type*} [PseudoMetricSpace F]
    {a : ℕ → Plane → F} {b : Plane → F} (hb : Continuous b)
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y, dist (a i y) (b y) ≤ ε)
    (hx : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun i ↦ a i (x i)) atTop (𝓝 (b z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [ht (ε/2) (by positivity),
    Metric.tendsto_nhds.mp ((hb.tendsto z).comp hx) _ (half_pos he)] with i hi hi'
  exact (dist_triangle _ (b (x i)) _).trans_lt
    ((add_lt_add_of_le_of_lt (hi (x i)) hi').trans_eq (add_halves ε))

theorem moving_jet (hf : ∀ i, flatOutside (f i) 1) (hm : flatOutside m 1)
    (hc : TendsOnThree f m) (hd : ContDiff ℝ 1 m)
    (hx : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun i ↦ f i (x i)) atTop (𝓝 (m z)) ∧
    Tendsto (fun i ↦ fderiv ℝ (f i) (x i)) atTop (𝓝 (fderiv ℝ m z)) := by
  refine ⟨moving_limit (a:=f) hd.continuous ?_ hx,
    moving_limit (a:=fun i ↦ fderiv ℝ (f i)) (hd.continuous_fderiv one_ne_zero) ?_ hx⟩
  · exact fun ε he ↦ (hc ε he).mono fun i hi y ↦ (full_near he (hf i) hm hi y).1
  · exact fun ε he ↦ (hc ε he).mono fun i hi y ↦ (full_near he (hf i) hm hi y).2

theorem shift_limit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {a : ℕ → Plane → F} {b : Plane → F}
    (ha : ∀ i, Continuous (a i)) (hu : ∀ i y, ‖a i y‖ ≤ D)
    (ht : ∀ {x : ℕ → Plane} {z : Plane}, Tendsto x atTop (𝓝 z) →
      Tendsto (fun i ↦ a i (x i)) atTop (𝓝 (b z)))
    (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hs : Tendsto s atTop (𝓝 r)) (hx : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun i ↦ shifted μ (s i) (a i) (x i)) atTop (𝓝 (shifted μ r b z)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ D)
  · exact fun i ↦ (shift_int (ha i) (hu i) μ _ _).aestronglyMeasurable
  · exact integrable_const _
  · exact fun i ↦ Eventually.of_forall fun y ↦ hu _ _
  · exact Eventually.of_forall fun y ↦ ht (hx.add (hs.smul tendsto_const_nhds))

theorem signed_limit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {a : ℕ → Plane → F} {b : Plane → F}
    (ha : ∀ i, Continuous (a i)) (hu : ∀ i y, ‖a i y‖ ≤ D)
    (ht : ∀ {x : ℕ → Plane} {z : Plane}, Tendsto x atTop (𝓝 z) →
      Tendsto (fun i ↦ a i (x i)) atTop (𝓝 (b z)))
    (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hs : Tendsto s atTop (𝓝 r)) (hx : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun i ↦ signedAverage μ (s i) (a i) (x i))
      atTop (𝓝 (signedAverage μ r b z)) := by
  have h₁ := shift_limit ha hu ht μ (hs.div_const 2) hx
  have h₂ := shift_limit ha hu ht μ (hs.div_const 2).neg hx
  have h₃ := shift_limit ha hu ht μ hs hx
  have h₄ := shift_limit ha hu ht μ hs.neg hx
  exact ((h₁.add h₂).const_smul (2/3:ℝ)).sub ((h₃.add h₄).const_smul (1/6:ℝ))

#print axioms full_near
#print axioms Tends_subseq
#print axioms moving_limit
#print axioms moving_jet
#print axioms shift_limit
#print axioms signed_limit
end Helmholtz.Paper.SmoothFamily
end
