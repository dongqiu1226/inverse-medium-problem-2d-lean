import Helmholtz.P1S5AngularModes
import Helmholtz.P1S5AngularProjection

/-!
Class C. Lemma 5.9, source/main.tex 3051–3059, 3082–3103.
Connect the function-space series on the circle and interval Fourier
coefficients. The sign projection has exactly the stated spectrum.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open MeasureTheory AddCircle Real
open scoped Classical
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1200000

theorem unroll (f : Wave) : coeff (fun x => f (x : Angle)) = fourierCoeff f := by
  ext l : 1
  rw [coeff,fourierCoeffOn_eq_integral,fourierCoeff_eq_intervalIntegral f l 0,
    zero_add,sub_zero]

theorem projected_coeff {a : ℤ → ℂ} {σ : Bool}
    (hs : Summable (fun n => ‖a (mode σ n)‖)) (l : ℤ) :
    coeff (fun x => proj a σ (x : Angle)) l = if l ∈ Set.range (mode σ) then a l else 0 := by
  rw [unroll,proj_coeff hs]

theorem proj_eval {a : ℤ → ℂ} {σ : Bool}
    (hs : Summable (fun n => ‖a (mode σ n)‖)) (x : Angle) :
    proj a σ x = ∑' n, a (mode σ n) * fourier (mode σ n) x := by
  exact (ContinuousMap.evalCLM ℂ x).map_tsum (proj_summable hs)

theorem proj_fixed {a : ℤ → ℂ} {σ : Bool}
    (hs : Summable (fun n => ‖a (mode σ n)‖)) :
    proj (fourierCoeff (proj a σ)) σ = proj a σ := by
  unfold proj
  apply tsum_congr
  intro n
  change fourierCoeff (proj a σ) (mode σ n) • _ = _
  rw [proj_coeff hs,if_pos (Set.mem_range_self n)]
  rfl

theorem modes_disjoint (σ : Bool) (n m : ℕ) : mode σ n ≠ mode (!σ) m := by
  cases σ <;> simp [mode] <;> omega

theorem proj_disjoint {a : ℤ → ℂ} {σ : Bool}
    (hs : Summable (fun n => ‖a (mode σ n)‖)) :
    proj (fourierCoeff (proj a σ)) (!σ) = 0 := by
  have he (n : ℕ) : mode (!σ) n ∉ Set.range (mode σ) := by
    rintro ⟨m,h⟩
    exact modes_disjoint σ m n h
  unfold proj
  have hz (n : ℕ) : series (fourierCoeff (proj a σ)) (!σ) n = 0 := by
    rw [series,proj_coeff hs,if_neg (he n),zero_smul]
  change ∑' n, series (fourierCoeff (proj a σ)) (!σ) n = 0
  simp [hz]

#print axioms unroll
#print axioms projected_coeff
#print axioms proj_eval
#print axioms proj_fixed
#print axioms modes_disjoint
#print axioms proj_disjoint
end Helmholtz.P1S5Angular
end
