import Helmholtz.P1S4Family

/-! Lemma 4.4, C. Continuity of the two parameter integrals
used below. Fixed-h compactness suffices for this step. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Quantize Helmholtz.P1S4Wave
open scoped Real
namespace Helmholtz.P1S4Actual

theorem continuous_integral {E : Type} [TopologicalSpace E] [MeasureSpace E] [OpensMeasurableSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)]
    {V : Pair → E → ℂ} (hc : Continuous (Function.uncurry V))
    {K : Set E} (hk : IsCompact K) (hs : ∀ p y, y ∉ K → V p y = 0) :
    Continuous (fun p => ∫ y, V p y) := by
  have he (p) : (∫ y, V p y) = ∫ y in K, V p y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (hs p)).symm
  simp_rw [he]
  exact continuous_parametric_integral_of_continuous hc hk

variable {a : Symbol} {h : ℝ} {L : Plane → ℂ}

theorem kernel_continuous (ha : Continuous (Function.uncurry a))
    (hk : HasCompactSupport (Function.uncurry a)) (hl : Continuous L) (h : ℝ) :
    Continuous (kernel a h L) := by
  let F := fun (p : Pair) (ξ : Plane) =>
    osc (h⁻¹ • (p.1-p.2)) ξ * ↑(a p.1 ξ)
  have hc : Continuous (Function.uncurry F) :=
    (osc_continuous.comp (show Continuous (fun z : Pair × Plane =>
      (h⁻¹ • (z.1.1-z.1.2),z.2)) by fun_prop)).mul
      (Complex.continuous_ofReal.comp (ha.comp (show Continuous
        (fun z : Pair × Plane => (z.1.1,z.2)) by fun_prop)))
  have he (p) (ξ) (hξ : ξ ∉ Prod.snd '' tsupport (Function.uncurry a)) : F p ξ = 0 := by
    have hz : a p.1 ξ = 0 := by
      by_contra hn
      exact hξ ⟨(p.1,ξ),subset_tsupport (Function.uncurry a) hn,rfl⟩
    simp [F,hz]
  have hi := continuous_integral hc (hk.isCompact.image continuous_snd) he
  exact (continuous_const.mul (continuous_const.mul hi)).mul (hl.comp continuous_snd)

theorem kernel_compact (hk : HasCompactSupport (Function.uncurry a))
    (hl : HasCompactSupport L) (h : ℝ) : HasCompactSupport (kernel a h L) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((hk.isCompact.image continuous_fst).prod hl.isCompact)
  rintro ⟨p,y⟩ hv
  constructor
  · by_contra hn
    have hz (ξ) : a p ξ = 0 := by
      by_contra he
      exact hn ⟨(p,ξ),subset_tsupport (Function.uncurry a) he,rfl⟩
    exact hv (by simp [kernel,inverse,hz])
  apply subset_tsupport L
  intro he
  exact hv (by simp [kernel,he])

#print axioms continuous_integral
#print axioms kernel_continuous
#print axioms kernel_compact
end Helmholtz.P1S4Actual
end
