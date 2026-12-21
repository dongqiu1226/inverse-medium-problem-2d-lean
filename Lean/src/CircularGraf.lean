import CircularVector

/-!
Lemma 5.1. From the scalar Graf series to the two-angle estimate on an
actual finite-measure medium region. The scalar special-function inputs
are still external verification tasks. The vector-valued expansion,
coefficient identity, Parseval and summed high-mode estimate are derived.
-/
noncomputable section
namespace Helmholtz.Simple.CircularData
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real
open Helmholtz.Simple.PhaseLift
open scoped ComplexConjugate

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem graf_bound {H : ℤ → ℂ} {V : ℤ → Lp ℂ 2 μ} {b : ℤ → ℝ}
    (ha : ∀ i, ∀ᵐ x ∂μ, ‖H i‖/4 * ‖V i x‖ ≤ b i)
    (i : ℤ) : ∀ᵐ x ∂μ, ‖pointMode H V i x‖ ≤ b i := by
  filter_upwards [ha i,Lp.coeFn_smul (Complex.I/4 * H i) (V i)] with x hx hs
  rw [pointMode,hs,Pi.smul_apply,norm_smul,norm_mul,norm_div,Complex.norm_I]
  norm_num
  <;> linarith

theorem graf_expansion {H : ℤ → ℂ} {V : ℤ → Lp ℂ 2 μ} {p : ℝ → Lp ℂ 2 μ}
    {b : ℤ → ℝ} (hb : Summable b) (h₀ : ∀ i, 0 ≤ b i)
    (ha : ∀ i, ∀ᵐ x ∂μ, ‖H i‖/4 * ‖V i x‖ ≤ b i)
    (hg : ∀ t, ∀ᵐ x ∂μ, HasSum (fun i =>
      character (-i) t * (Complex.I/4 * H i * V i x)) (p t x)) :
    Expansion p (pointMode H V) := by
  refine scalar_expansion hb h₀ (graf_bound ha) ?_
  intro t
  have hall : ∀ᵐ x ∂μ, ∀ i, pointMode H V i x = Complex.I/4 * H i * V i x :=
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (Complex.I/4 * H i) (V i))
  filter_upwards [hall,hg t] with x hx hy
  simpa only [hx] using hy

theorem graf_absSum {H : ℤ → ℂ} {V : ℤ → Lp ℂ 2 μ} {b : ℤ → ℝ}
    (hb : Summable b) (h₀ : ∀ i, 0 ≤ b i)
    (ha : ∀ i, ∀ᵐ x ∂μ, ‖H i‖/4 * ‖V i x‖ ≤ b i) :
    absSum (pointMode H V) ≤ Real.sqrt (μ.real univ) * ∑' i, b i := by
  have hi (i : ℤ) := finite_norm (h₀ i) (graf_bound ha i)
  have hs := hb.mul_left (Real.sqrt (μ.real univ))
  have ha' : Summable (fun i => ‖pointMode H V i‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) hi
  unfold absSum
  rw [← tsum_mul_left]
  exact ha'.tsum_le_tsum hi hs

theorem graf_energy {H : ℤ → ℂ} {V : ℤ → Lp ℂ 2 μ}
    {p g f : ℝ → Lp ℂ 2 μ} (B : Response (Lp ℂ 2 μ))
    {b : ℤ → ℝ} (hb : Summable b) (h₀ : ∀ i, 0 ≤ b i)
    (ha : ∀ i, ∀ᵐ x ∂μ, ‖H i‖/4 * ‖V i x‖ ≤ b i)
    (hG : ∀ t, ∀ᵐ x ∂μ, HasSum (fun i =>
      character (-i) t * (Complex.I/4 * H i * V i x)) (p t x))
    (hg : Expansion g (planeMode (-Complex.I) V))
    (hf : Expansion f (planeMode Complex.I V))
    {k C : ℝ} (hk : 0 < k) {N : ℕ} (hL : ∀ i : ℤ, i.natAbs ≤ N → k*‖H i‖^2 ≤ C)
    {D ρ : ℝ} (hd : 0 ≤ D) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1)
    (ht : ∀ i : ℤ, N < i.natAbs → b i ≤ D * ρ^i.natAbs) :
    k * areaEnergy (measurement B p p 1) ≤
      lowBound C * areaEnergy (measurement B g f (farPrefactor k)) +
      2 * k * responseBound B * (μ.real univ)^2 * D * ρ^N * (∑' i, b i)^3 := by
  have hp := graf_expansion hb h₀ ha hG
  let a := pointMode H V
  let R := Real.sqrt (μ.real univ)
  let S := ∑' i, b i
  have hs : 0 ≤ S := tsum_nonneg h₀
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hA : 0 ≤ absSum a := tsum_nonneg (fun _ => norm_nonneg _)
  have ht' (i : ℤ) (hi : N < i.natAbs) : ‖a i‖ ≤ (R * D) * ρ^i.natAbs := by
    rw [mul_assoc]
    exact (finite_norm (h₀ i) (graf_bound ha i)).trans (mul_le_mul_of_nonneg_left (ht i hi) hR)
  have hsum : absSum a ≤ R*S := graf_absSum hb h₀ ha
  have hq : quadraticSum a ≤ (R*S)^2 := by
    have h₁ : quadraticSum a ≤ absSum a * absSum a := by
      calc
        _ ≤ ∑' i, absSum a * ‖a i‖ := by
          refine (quadratic_summable hp.2.1).tsum_le_tsum ?_ (hp.2.1.mul_left (absSum a))
          intro i
          rw [sourceEnergy,pow_two]
          exact mul_le_mul_of_nonneg_right
            (hp.2.1.le_tsum i (fun _ _ => norm_nonneg _)) (norm_nonneg _)
        _ = _ := by rw [tsum_mul_left] <;> rfl
    exact h₁.trans (by rw [pow_two]; exact mul_le_mul hsum hsum hA (by positivity))
  refine (comparison_exponential B hp hg hf hk hL (mul_nonneg hR hd) hρ hr ht').trans ?_
  apply add_le_add le_rfl
  have h₁ : 0 ≤ k * responseBound B := by unfold responseBound; positivity
  have h₂ := mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2)
  have h₃ := mul_le_mul_of_nonneg_left hsum (show 0 ≤ R * D * ρ^N by positivity)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h₂ h₃ (by positivity) (by positivity)) h₁).trans_eq ?_
  have h₄ : R^2 = μ.real univ := Real.sq_sqrt (by positivity)
  change k * responseBound B * (2*(R*S)^2 * (R*D*ρ^N * (R*S))) =
    2 * k * responseBound B * (μ.real univ)^2 * D * ρ^N * S^3
  rw [← h₄]
  ring

#print axioms graf_bound
#print axioms graf_expansion
#print axioms graf_absSum
#print axioms graf_energy
end Helmholtz.Simple.CircularData
end
