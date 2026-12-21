import GeStationaryFar

/-!
Lemma 5.7, lines 1891–1893. Classification C.
On the small ball kρ < 1 only the elementary field bound and
the Jacobi lower bound are used. Constants do not depend on k.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

variable {ι : Type} [Fintype ι] {χ : Cuts ι} {Ω : ι → Set ℝ}
  {F : Optics} {q : PairX} {R c k A L C : ℝ}

def edgeBudget (L A : ℝ) := (edgeMeasure L).real univ * ((2*jetCost A)*(2*jetCost A))

def crude (N : ℕ) (L A : ℝ) := (N:ℝ)*(edgeBudget L A)^2

def uniformError (N : ℕ) (L A c C : ℝ) := (N:ℝ)*C + crude N L A + leadingBudget c

theorem crude_nonneg (N : ℕ) (L A : ℝ) : 0 ≤ crude N L A := by
  unfold crude
  positivity

theorem error_pos (N : ℕ) (L A : ℝ) (hc : 0 < c) (hC : 0 ≤ C) :
    0 < uniformError N L A c C :=
  add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) (crude_nonneg _ _ _)) (leadingBudget_pos hc)

theorem bounded_link (h : F.Regular R A) (hχ : ArcCover χ Ω L A) (hk : 1 ≤ k)
    (σ τ : Bool) (q : PairX) (i : ι) :
    ‖localIntegral (edgeMeasure L) (F.field R k σ) (F.field R k τ) (χ i) q‖ ≤
      edgeBudget L A := by
  letI : IsFiniteMeasure (edgeMeasure L) :=
    ⟨by simp [edgeMeasure,Measure.restrict_apply]⟩
  let f := localization (F.field R k σ) (F.field R k τ) χ i q
  have hi : Integrable f (edgeMeasure L) :=
    (localized_integrable hχ.1 (h.field_bound hk σ) (h.field_bound hk τ) q i).2
  change ‖∫ y, f y ∂edgeMeasure L‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  have ht : (∫ _s, (2*jetCost A)*(2*jetCost A) ∂edgeMeasure L) = edgeBudget L A := by
    rw [integral_const,smul_eq_mul]
    rfl
  rw [← ht]
  apply integral_mono hi.norm (integrable_const _)
  intro s
  change ‖f s‖ ≤ _
  rw [show f s = (χ i s:ℂ) * link (F.field R k σ) (F.field R k τ) q s from rfl,
    norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hχ.1.cut_bound i s)).trans
    (link_bound (h.field_bound hk σ) (h.field_bound hk τ) q s)

theorem crude_bound (h : F.Regular R A) (hχ : ArcCover χ Ω L A)
    (hk : 1 ≤ k) (σ τ : Bool) (q : PairX) :
    |physicalKernel F R L k χ σ τ q| ≤ crude (Fintype.card ι) L A*k := by
  have hp := zero_lt_one.trans_le hk
  rw [physicalKernel,kernel,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (bounded_link h hχ hk σ τ q i) 2)) hp.le).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,crude,mul_comm k]

#print axioms crude_nonneg
#print axioms error_pos
#print axioms bounded_link
#print axioms crude_bound
end Helmholtz.Paper.Stationary
end
