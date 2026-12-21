import ScTaylorBounds

/-!
Lemma 4.2, lines 823–828. A single moment budget
covers exactly the kernels that remain after the first-order
cancellation. Bounds are uniform before choosing h.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


structure KernelBudget (a : Phase → ℝ) (D : ℝ) : Prop where
  base : momentCap a D
  lap : momentCap (lapSym a) D
  momentum : ∀ i, momentCap (momentumSym a i) D
  first : ∀ i, momentCap (dxSym a i) D
  second : ∀ i, momentCap (dxSym (dxSym a i) i) D

variable {a : Phase → ℝ} {D C h : ℝ} {u w : Plane → ℝ}

theorem simultaneous_moments (g : Coord → Phase → ℝ) (hg : ∀ i, Regular (g i)) :
    ∃ D, 0 < D ∧ ∀ i, momentCap (g i) D := by
  choose B hB hb using fun i ↦ moment_cap (hg i).smooth (hg i).compact
  have hn : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ ↦ (hB i).le
  refine ⟨(∑ i,B i)+1,by positivity,?_⟩
  intro i
  exact moment_enlarge (hb i) ((Finset.single_le_sum (f := B) (fun j _ ↦ (hB j).le)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one))

theorem kernel_budget (ha : Regular a) : ∃ D : ℝ, 0 < D ∧ KernelBudget a D := by
  obtain ⟨A,hA,ha'⟩ := moment_cap ha.smooth ha.compact
  obtain ⟨B,hB,hb⟩ := moment_cap (regular_lap ha).smooth (regular_lap ha).compact
  obtain ⟨C,hC,hc⟩ := simultaneous_moments (momentumSym a) (regular_momentum ha)
  have he (i : Coord) : Regular (dxSym a i) := regular_step ha _
  obtain ⟨D,hD,hd⟩ := simultaneous_moments _ he
  obtain ⟨E,hE,hg⟩ := simultaneous_moments (fun i ↦ dxSym (dxSym a i) i)
    (fun i ↦ regular_step (he i) _)
  exact ⟨A+B+C+D+E,by positivity,
    ⟨moment_enlarge ha' (by linarith),moment_enlarge hb (by linarith),
      fun i ↦ moment_enlarge (hc i) (by linarith),
      fun i ↦ moment_enlarge (hd i) (by linarith),
      fun i ↦ moment_enlarge (hg i) (by linarith)⟩⟩

theorem phase_plain (hh : 0 < h) (hb : momentCap a D) (x y : Plane) :
    ‖leftPhase h a x y‖ ≤ 8*D * diagonalTail (phaseScale h) x y := by
  simpa only [pow_zero,one_mul] using phase_moments hh hb x y 0 (by decide)

def baseCost (h C D : ℝ) (x y : Plane) :=
  C*roughLoss h*(8*D)*diagonalTail (phaseScale h) x y

theorem plain_cost (hh : 0 < h) (hb : momentCap a D) (x y : Plane)
    {b : ℝ} (he : |b| ≤ C*roughLoss h) :
    ‖(b:ℂ)*leftPhase h a x y‖ ≤ baseCost h C D x y := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul he (phase_plain hh hb x y) (norm_nonneg _)
    ((abs_nonneg _).trans he)).trans_eq (by unfold baseCost; ring)

theorem shifted_cost (hh : 0 < h) (hc : 0 < C) (hb : momentCap a D)
    (x y : Plane) {b : ℝ} {n : ℕ} (hn : n ≤ 2) (he : |b| ≤ C*roughLoss h*‖x-y‖^n) :
    ‖(b:ℂ)*leftPhase h a x y‖ ≤ (phaseScale h)^n*baseCost h C D x y := by
  have hp : 0 < roughLoss h := by unfold roughLoss; positivity
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (phase_moments hh hb x y n hn)
    (by positivity : 0 ≤ C*roughLoss h)).trans_eq (by unfold baseCost; ring)

theorem component_correction (hh : 0 < h) (hc : 0 < C)
    (hb : DivergenceBounds u w h C) (ha : KernelBudget a D)
    (x y : Plane) (i : Coord) :
    ‖correctionAt h u a x y i‖ ≤ (phaseScale h+2*h)*baseCost h C D x y := by
  have he := shifted_cost hh hc (ha.momentum i) x y (n := 1)
    (b := coefficientSlope u y i - coefficientSlope u x i) (by decide)
    (by simpa only [pow_one] using hb.variation x y i)
  rw [pow_one] at he
  unfold correctionAt
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul (Complex.I*(h:ℂ)),norm_mul Complex.I,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hh]
  have h₁ := plain_cost hh (ha.second i) x y (hb.value x)
  have h₂ := plain_cost hh (ha.first i) x y (hb.slope x i)
  exact (add_le_add he (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) hh.le)).trans_eq (by ring)

#print axioms simultaneous_moments
#print axioms kernel_budget
#print axioms phase_plain
#print axioms plain_cost
#print axioms shifted_cost
#print axioms component_correction

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
