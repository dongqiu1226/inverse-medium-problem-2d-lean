import GeCriticalValue

/-!
Appendix B.2, lines 2958 and 2990. Classification A/C.
Coordinate derivatives along words in the two unit basis vectors,
including repetitions. Operator-norm bounds are inherited from the
original multilinear derivatives without a factorial loss.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

abbrev Indices := List (Fin 2)
abbrev Multi (n : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ Plane) ℝ

def letters : (w : Indices) → Fin w.length → Plane
  | [] => fun i ↦ Fin.elim0 i
  | l::w => Fin.cons (basisVec l) (letters w)

theorem basis_norm (l : Fin 2) : ‖basisVec l‖ = 1 := by
  have h : ‖basisVec l‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,inner_basis]
    fin_cases l <;> simp [basisVec]
  nlinarith [norm_nonneg (basisVec l)]

theorem letters_unit (w : Indices) (i : Fin w.length) : ‖letters w i‖ = 1 := by
  induction w with
  | nil => exact Fin.elim0 i
  | cons l w ih =>
    refine Fin.cases ?_ ?_ i
    · simpa [letters] using basis_norm l
    · intro j
      simpa [letters] using ih j

theorem letter_bound (w : Indices) (A : Multi w.length) : ‖A (letters w)‖ ≤ ‖A‖ := by
  simpa [letters_unit] using A.le_opNorm (letters w)

def atLetters (w : Indices) : Multi w.length →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun A ↦ A (letters w)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : Multi w.length →ₗ[ℝ] ℝ)
    1 (fun A ↦ by simpa using letter_bound w A)

def word (f : Plane → ℝ) : Indices → Plane → ℝ
  | [] => f
  | l::w => axis (word f w) (basisVec l)

variable {N : ℕ} {f : Plane → ℝ} {x : Plane} {w : Indices}

theorem word_apply (hf : NearC N f x) (h : w.length ≤ N) :
    word f w x = iteratedFDeriv ℝ w.length f x (letters w) := by
  induction w generalizing x with
  | nil => simp [word]
  | cons l w ih =>
    have hen : word f w =ᶠ[𝓝 x] fun y ↦
        atLetters w (iteratedFDeriv ℝ w.length f y) := by
      filter_upwards [hf.around] with y hy
      exact ih hy (by simp at h; omega)
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length f) x := by
      have hr : ContDiffAt ℝ 1 (iteratedFDeriv ℝ w.length f) x :=
        hf.at_point.iteratedFDeriv_right
          (by exact_mod_cast (show 1+w.length ≤ N by simpa [Nat.add_comm] using h))
      exact hr.differentiableAt one_ne_zero
    have hc := (atLetters w).hasFDerivAt.comp x hd.hasFDerivAt
    rw [word,axis,hen.fderiv_eq]
    change fderiv ℝ (atLetters w ∘ iteratedFDeriv ℝ w.length f) x (basisVec l) =
      iteratedFDeriv ℝ (w.length+1) f x (Fin.cons (basisVec l) (letters w))
    rw [hc.fderiv,iteratedFDeriv_succ_apply_left]
    change fderiv ℝ (iteratedFDeriv ℝ w.length f) x (basisVec l) (letters w) = _
    simp

theorem word_bound (hf : NearC N f x) (h : w.length ≤ N) :
    |word f w x| ≤ ‖iteratedFDeriv ℝ w.length f x‖ := by
  rw [word_apply hf h,← Real.norm_eq_abs]
  exact letter_bound w _

theorem word_congr {g : Plane → ℝ} (he : f =ᶠ[𝓝 x] g) (w : Indices) :
    word f w x = word g w x := by
  induction w generalizing x with
  | nil => exact he.eq_of_nhds
  | cons l w ih =>
    simp only [word]
    apply axis_congr
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    exact ih hy

#print axioms basis_norm
#print axioms letters_unit
#print axioms letter_bound
#print axioms word_apply
#print axioms word_bound
#print axioms word_congr
end Helmholtz.Concentration.BTwo.Ge
end
