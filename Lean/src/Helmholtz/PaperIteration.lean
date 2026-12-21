import Helmholtz.KernelLocality
import Helmholtz.DistributionIteration

/-!
Lemma 4.9 of the manuscript, stated with distribution kernels on the
product plane, finite input and output scales, and operator norm errors.
All local statements are made on the right of h = 0.
-/
noncomputable section
namespace Helmholtz.Nontrapping
open MeasureTheory Metric Helmholtz.KernelLocality
open scoped ContDiff

abbrev PlaneKernel := Kernel (Plane × Plane)

/-- The Schwartz kernel relation restricted to real probes. Its complex
values encode both parts of the complex L² pairing. -/
def RepresentsKernel (K : PlaneKernel) (T : Signal →L[ℂ] Signal) : Prop :=
  ∀ (φ ψ : Plane → ℝ) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hd' : ContDiff ℝ ∞ ψ) (hc' : HasCompactSupport ψ),
    K (tensor φ ψ hd hc hd' hc') =
      inner ℂ (realTest φ hd hc) (T (realTest ψ hd' hc'))

def orderedRegion (R : ℝ) (w : Plane → ℝ) (γ : ℝ) : Set (Plane × Plane) :=
  {p | p.1 ∈ ball (0 : Plane) R ∧ p.2 ∈ ball (0 : Plane) R ∧ w p.1 + γ ≤ w p.2}

/-- The order gain has the sign appropriate to the input variable y.
The leading minus in the equation is moved into the strict operator. -/
-- Paper Lemma 4.9, lines 1253–1271. Classification C (proof for this application).
theorem from_dsupport {K : PlaneKernel} {T : Signal →L[ℂ] Signal} {R γ : ℝ}
    {w : Plane → ℝ} (hrep : RepresentsKernel K T)
    (hs : Distribution.dsupport K ⊆ orderedRegion R w γ) :
    TensorSupport (closedBall (0 : Plane) R) w γ (-T) := by
  intro φ ψ hd hc hd' hc' sep
  rw [ContinuousLinearMap.neg_apply, inner_neg_right, ← hrep φ ψ hd hc hd' hc']
  apply neg_eq_zero.mpr
  apply outside_support
  intro p hp hK
  obtain ⟨hx, hy⟩ := tensor_tsupport φ ψ hp
  obtain ⟨hsx, hsy, hlo⟩ := hs hK
  exact (not_lt_of_ge hlo)
    (sep p.1 hx p.2 hy (ball_subset_closedBall hsx) (ball_subset_closedBall hsy))

/-- It suffices to check rapid decay at natural orders. -/
-- Paper Lemma 4.9, lines 1253–1271. Classification C (proof for this application).
theorem operator_all_orders {q : ℕ} (A T : ℝ → Fin q → Signal →L[ℂ] Signal)
    (err : ∀ n : ℕ, 0 < n → ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℝ, 0 < r ∧
      ∀ k : ℝ, 0 < k → k < r → ∀ j, ‖A k j - T k j‖ ≤ C * k ^ n) :
    ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℝ, 0 < r ∧
      ∀ k : ℝ, 0 < k → k < r → ∀ j, ‖-A k j - -T k j‖ ≤ C * k ^ M := by
  intro M hM
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hn₀ : 0 < n := by exact_mod_cast (hM.trans hn)
  obtain ⟨C, hC, r, hr, h⟩ := err n hn₀
  refine ⟨C, hC, min r 1, lt_min hr zero_lt_one, ?_⟩
  intro k hk hk' j
  obtain ⟨hr', h1⟩ := lt_min_iff.mp hk'
  have hp := Real.rpow_le_rpow_of_exponent_ge hk h1.le hn.le
  rw [Real.rpow_natCast] at hp
  rw [show -A k j - -T k j = -(A k j - T k j) by abel, norm_neg]
  exact (h k hk hr' j).trans (mul_le_mul_of_nonneg_left hp hC)

/-- Lines 1253–1271. On a compact ball the pairwise gap is equivalent
to L γ > max w - min w. Kernel distributions may depend on k and j.
The statement does not require a global elliptic inverse, a pointwise
function kernel, or any hypothesis on the measures of the level sets.
ScaleEstimate uses a finset of products, includes the empty product and
chooses the leading constant before the requested real exponent M. -/
-- Paper Lemma 4.9, lines 1253–1271. Classification C (proof for this application).
theorem paper_finite_iteration {q L : ℕ} (σ : Fin q → ℝ) (hσ : ∀ j, 0 < σ j)
    (A : ℝ → Fin q → Signal →L[ℂ] Signal) (u g : ℝ → Signal)
    {R γ d B : ℝ} (hR : 0 < R) (hγ : 0 < γ) (hd : 0 < d) (hB : 0 ≤ B)
    (w : Plane → ℝ) (hw : ContinuousOn w (closedBall (0 : Plane) R))
    (gap : ∀ x ∈ closedBall (0 : Plane) R, ∀ y ∈ closedBall (0 : Plane) R,
      w x - w y < (L : ℝ) * γ)
    (eqn : ∀ k : ℝ, 0 < k → k < d →
      u k = g k - ∑ j : Fin q, A k j (u (σ j * k)))
    (hA : ∀ k : ℝ, 0 < k → k < d → ∀ j, ‖A k j‖ ≤ B)
    (supported : ∃ T : ℝ → Fin q → Signal →L[ℂ] Signal,
      (∀ k : ℝ, 0 < k → k < d → ∀ j, ∃ K : PlaneKernel,
        RepresentsKernel K (T k j) ∧ Distribution.dsupport K ⊆ orderedRegion R w γ) ∧
      ∀ n : ℕ, 0 < n → ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℝ, 0 < r ∧
        ∀ k : ℝ, 0 < k → k < r → ∀ j, ‖A k j - T k j‖ ≤ C * k ^ n) :
    ScaleEstimate σ L u g := by
  obtain ⟨T, hT, err⟩ := supported
  have ne : (closedBall (0 : Plane) R).Nonempty := ⟨0, mem_closedBall_self hR.le⟩
  have compact := isCompact_closedBall (0 : Plane) R
  obtain ⟨a, ha, hmin⟩ := compact.exists_isMinOn ne hw
  obtain ⟨b, hb, hmax⟩ := compact.exists_isMaxOn ne hw
  have width : w b - w a < (L : ℝ) * γ := gap b hb a ha
  refine distribution_iteration σ hσ A (fun k j => -T k j) u g
    (closedBall 0 R) isClosed_closedBall w hw hB hd (show w a ≤ w b from hmin hb)
    (fun _ hx => ⟨hmin hx, hmax hx⟩) ?_ width eqn hA (operator_all_orders A T err)
  intro k hk hk' j
  obtain ⟨K, hrep, hs⟩ := hT k hk hk' j
  exact from_dsupport hrep hs

#print axioms from_dsupport
#print axioms operator_all_orders
#print axioms paper_finite_iteration

end Helmholtz.Nontrapping
end
