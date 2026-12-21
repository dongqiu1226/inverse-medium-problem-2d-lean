import ScMedia

/-!
Lemmas 4.2–4.3, lines 788–794 and 919–927. Standard spectral
theorem applied to the maximal positive graph. The same graph
realises the weighted physical forcing and the unitary dynamics.
At nonreal energy this yields the precise physical resolvent
and the finite-time representation, with no domain restriction
on the forcing. Real-axis radiation is treated separately.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


/-- The scalar multiplication version of the spectral theorem.
All multiplicities may be encoded in Ω. Redefine E on a null
set to obtain a pointwise nonnegative representative. -/
def PositiveSpectralTheorem : Prop :=
  ∀ A : Graph, PositiveSA A →
    ∃ (Ω : Type) (meas : MeasurableSpace Ω),
      letI := meas
      ∃ (μ : Measure Ω) (Φ : Coordinates μ)
      (E : Ω → ℝ), SFinite μ ∧ Function.Surjective Φ ∧ Measurable E ∧
      (∀ ξ, 0 ≤ E ξ) ∧ ∀ x y : Signal, A x y ↔ spectralGraph Φ E x y

variable {m : Plane → ℝ} {h ε σ k C : ℝ}

theorem realise (spec : PositiveSpectralTheorem)
    (p : Weights m) (hm : ∀ x, 0 < m x) (h : ℝ) :
    ∃ (Ω : Type) (meas : MeasurableSpace Ω),
      letI := meas
      ∃ (μ : Measure Ω) (Φ : Coordinates μ)
      (E : Ω → ℝ), SFinite μ ∧ Function.Surjective Φ ∧ Measurable E ∧
      (∀ ξ, 0 ≤ E ξ) ∧ ∀ x y : Signal,
        operator p h x y ↔ spectralGraph Φ E x y :=
  spec _ (operator_positive p hm h)

def forced (p : Weights m) (R : Op) : Op := p.B.comp (R.comp p.B)

theorem conjugated_resolvent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Φ : Coordinates μ} {E : Ω → ℝ} {R : Op} {z : ℂ}
    (p : Weights m) (hm : ∀ x, 0 < m x)
    (rep : ∀ x y, operator p h x y ↔ spectralGraph Φ E x y)
    (hr : ∀ f v, spectralGraph Φ E v (f + z • v) ↔ R f = v) (f u : Signal) :
    stationary m h z u f ↔ forced p R f = u := by
  rw [stationary_iff p hm,rep,hr,forced,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  constructor
  · intro he
    rw [he,inverse_root p hm]
  · intro he
    rw [← he,root_inverse p hm]

theorem forced_bound (p : Weights m) (hb : ‖p.B‖ ≤ Real.sqrt C) (hc : 0 ≤ C)
    {R : Op} (he : 0 < ε) (hr : ‖R‖ ≤ ε⁻¹) : ‖forced p R‖ ≤ C / ε := by
  calc
    _ ≤ ‖p.B‖ * ‖R.comp p.B‖ := p.B.opNorm_comp_le _
    _ ≤ Real.sqrt C * (ε⁻¹ * Real.sqrt C) := by
      exact mul_le_mul hb ((R.opNorm_comp_le _).trans
        (mul_le_mul hr hb (norm_nonneg _) (by positivity)))
          (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [mul_left_comm,← sq,Real.sq_sqrt hc,div_eq_inv_mul]

theorem physical_dynamics (spec : PositiveSpectralTheorem)
    (p : Weights m) (hm : ∀ x, 0 < m x) (hb : ‖p.B‖ ≤ Real.sqrt C)
    (hc : 0 ≤ C) (hh : 0 < h) (hσ : |σ| = 1) :
    ∃ (Ω : Type) (meas : MeasurableSpace Ω),
      letI := meas
      ∃ (μ : Measure Ω) (Φ : Coordinates μ)
      (E : Ω → ℝ) (U : ℝ → Op) (R : ℝ → ℝ → Op),
      SFinite μ ∧ Function.Surjective Φ ∧ Measurable E ∧
      (∀ ξ, 0 ≤ E ξ) ∧ (∀ x y, operator p h x y ↔ spectralGraph Φ E x y) ∧
      (∀ t, Mult Φ (phase E (σ*t) h) (U t)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ k, ‖R ε k‖ ≤ ε⁻¹ ∧
        ‖forced p (R ε k)‖ ≤ C / ε ∧
        (∀ f u, stationary m h (pole σ k ε) u f ↔ forced p (R ε k) f = u) ∧
        ∀ f : Signal, ∀ T : ℝ, 0 ≤ T →
          R ε k f = timePiece U σ h k ε 0 T f + wave U σ h k ε (R ε k f) T := by
  obtain ⟨Ω,meas,hq⟩ := realise spec p hm h
  letI := meas
  obtain ⟨μ,Φ,E,sf,onto,hE,hn,rep⟩ := hq
  obtain ⟨U,R,ev,hr⟩ := finite_time_spectral onto hE hσ hh
  refine ⟨Ω,meas,μ,Φ,E,U,R,sf,onto,hE,hn,rep,ev,?_⟩
  intro ε he k
  obtain ⟨hnorm,hre,hformula⟩ := hr ε he k
  exact ⟨hnorm,forced_bound p hb hc he hnorm,conjugated_resolvent p hm rep hre,hformula⟩

#print axioms operator_positive
#print axioms realise
#print axioms conjugated_resolvent
#print axioms forced_bound
#print axioms physical_dynamics

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
