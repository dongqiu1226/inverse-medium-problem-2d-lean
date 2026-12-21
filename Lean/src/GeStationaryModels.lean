import GeStationaryJacobi

/-!
Lemma 5.7, lines 1885–1891. Classification C.
Sum the leading terms at the actual endpoints. Each uses a unit
sum of squared cutoffs. The normal kernel counts both orientations.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

variable {ι : Type} [Fintype ι] {χ : Cuts ι} {Ω : ι → Set ℝ}
  {F : Optics} {q : PairX} {R c k : ℝ}

def leadingBudget (c : ℝ) := 2*((c^2)⁻¹/(32*π*c))

theorem leadingBudget_pos (hc : 0 < c) : 0 < leadingBudget c := by
  unfold leadingBudget
  positivity

theorem model_sum (h : Geometry F R c) (hq : Distinct R q) (hk : 0 < k)
    (hχ : ArcSquare χ) (σ τ : Bool) :
    k*(∑ i, ∑ e : Bool, F.contribution k q (mainAmplitude F σ τ (χ i) q) e) =
      model F σ τ q := by
  rw [Finset.sum_comm,Finset.mul_sum,model]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.mul_sum]
  simp_rw [jacobi_side h hq hk,← Finset.sum_mul,hχ.2.2,one_mul]

theorem weight_bounds {m : ℝ} (hc : 0 < c) (h : m ∈ Icc c 1) (σ τ : Bool) :
    multiplier σ τ m ∈ Icc (0:ℝ) ((c^2)⁻¹) := by
  have hp := hc.trans_le h.1
  have hv : m^2 ≤ 1 := by nlinarith [h.2]
  have hu : c^2 ≤ m^2 := pow_le_pow_left₀ hc.le h.1 _
  have ht : 1 ≤ (c^2)⁻¹ := (one_le_inv₀ (by positivity)).mpr (hu.trans hv)
  have hi : (m^2)⁻¹ ≤ (c^2)⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).mpr hu
  cases σ <;> cases τ <;> simp only [multiplier,Bool.false_eq_true,if_false,if_true,
    mem_Icc] <;> constructor <;> first | positivity | exact ht | exact hi | exact hv.trans ht

theorem model_measurable (h : Geometry F R c) (σ τ : Bool) :
    Measurable (model F σ τ) := by
  apply Finset.measurable_sum
  intro e _
  have hh := h.2.2.2.1 e
  have hj := h.2.2.1
  cases σ <;> cases τ <;> simp only [oneSide,multiplier,Bool.false_eq_true,if_false,if_true]
    <;> fun_prop

theorem model_bound (h : Geometry F R c) (hq : Distinct R q) (σ τ : Bool) :
    |model F σ τ q| ≤ leadingBudget c/gapRadius q := by
  have hc := h.1
  have hd := hq.gap
  obtain ⟨hj,he⟩ := h.2.2.2.2 q hq
  have hp := (mul_pos hc hd).trans_le hj
  have ht (e : Bool) : |oneSide F σ τ q e| ≤ (c^2)⁻¹/(32*π*(c*gapRadius q)) := by
    obtain ⟨_,_,hm,hm',_,_⟩ := he e
    obtain ⟨ha,hb⟩ := weight_bounds hc ⟨hm,hm'⟩ σ τ
    rw [oneSide,abs_of_nonneg (div_nonneg ha (by positivity))]
    gcongr
  rw [model,Fintype.sum_bool,leadingBudget]
  refine (abs_add_le _ _).trans ((add_le_add (ht _) (ht _)).trans_eq ?_)
  field_simp
  <;> ring

theorem normal_model (F : Optics) (q : PairX) :
    model F true false q = (32*π)⁻¹ * (2/F.jacobi q) := by
  rw [model,Fintype.sum_bool]
  simp only [oneSide,multiplier,if_true,Bool.false_eq_true,if_false,div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms leadingBudget_pos
#print axioms model_sum
#print axioms weight_bounds
#print axioms model_measurable
#print axioms model_bound
#print axioms normal_model
end Helmholtz.Paper.Stationary
end
