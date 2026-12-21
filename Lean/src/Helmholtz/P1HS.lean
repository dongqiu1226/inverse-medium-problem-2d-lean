import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.NormNum

/-! Section 6, lines 2483–2507 and 2573–2584, category C.
An actual complex Hilbert–Schmidt space represented by square-summable columns.
The domain and codomain may differ. All sums below are unconditional. -/

noncomputable section
open ContinuousLinearMap
open scoped InnerProduct
namespace Helmholtz.Instability.P1HS

variable {ι κ X Y Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]

abbrev Columns (ι Y : Type*) [NormedAddCommGroup Y] := lp (fun _ : ι => Y) 2

omit [InnerProductSpace ℂ Y] [CompleteSpace Y] in
theorem energy (v : Columns ι Y) : HasSum (fun j => ‖v j‖ ^ 2) (‖v‖ ^ 2) := by
  simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) v

variable (b : HilbertBasis ι ℂ X)

omit [CompleteSpace X] in
theorem summation (v : Columns ι Y) (x : X) :
    Summable (fun i => b.repr x i • v i) ∧
      ‖∑' i, b.repr x i • v i‖ ≤ ‖v‖ * ‖x‖ := by
  have h : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  obtain ⟨C, -, hc, hs⟩ := Real.inner_le_Lp_mul_Lq_hasSum_of_nonneg h
    (norm_nonneg (b.repr x)) (norm_nonneg v)
    (fun i => norm_nonneg (b.repr x i)) (fun i => norm_nonneg (v i))
    (by simpa using energy (b.repr x)) (by simpa using energy v)
  have hN : HasSum (fun i => ‖b.repr x i • v i‖) C := by simpa only [norm_smul] using hs
  refine ⟨hN.summable.of_norm, (norm_tsum_le_tsum_norm hN.summable).trans ?_⟩
  rw [hN.tsum_eq, mul_comm, ← b.repr.norm_map x]
  exact hc

def synth (v : Columns ι Y) : X →L[ℂ] Y :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' i, b.repr x i • v i
      map_add' := by
        intro x y
        simp only [map_add, lp.coeFn_add, Pi.add_apply, add_smul]
        exact (summation b v x).1.tsum_add (summation b v y).1
      map_smul' := by
        intro c x
        simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_assoc, RingHom.id_apply]
        exact (summation b v x).1.tsum_const_smul c }
    ‖v‖ (fun x => (summation b v x).2)

theorem synth_column (v : Columns ι Y) (i : ι) : synth b v (b i) = v i := by
  classical
  change (∑' j, b.repr (b i) j • v j) = v i
  rw [tsum_eq_single i]
  · simp [b.repr_self]
  · intro j hji
    simp [b.repr_self, lp.single_apply, hji]

omit [CompleteSpace X] [CompleteSpace Y] in
theorem eq_of_columns {A B : X →L[ℂ] Y} (h : ∀ i, A (b i) = B (b i)) : A = B := by
  ext x
  have ha := (b.hasSum_repr x).mapL A
  have hb := (b.hasSum_repr x).mapL B
  simp only [map_smul, h] at ha hb
  exact ha.unique hb

def includeHS : Columns ι Y →L[ℝ] (X →L[ℂ] Y) :=
  LinearMap.mkContinuous
    { toFun := synth b
      map_add' := by
        intro v w
        apply eq_of_columns b
        intro i
        simp [synth_column]
      map_smul' := by
        intro c v
        apply eq_of_columns b
        intro i
        simp [synth_column] }
    1 (fun v => by
      rw [one_mul]
      exact (synth b v).opNorm_le_bound (norm_nonneg v) (fun x => (summation b v x).2))

theorem column (v : Columns ι Y) (i : ι) : includeHS b v (b i) = v i := synth_column b v i

theorem faithful : Function.Injective (includeHS (Y := Y) b) := by
  intro v w h
  ext i
  rw [← column b v, h, column]

theorem lift {A : X →L[ℂ] Y} {E : ℝ} (h : HasSum (fun i => ‖A (b i)‖ ^ 2) E) :
    ∃ v : Columns ι Y, includeHS b v = A ∧ ‖v‖ ^ 2 = E := by
  let v : Columns ι Y := ⟨fun i => A (b i), memℓp_gen (by simpa using h.summable)⟩
  exact ⟨v, eq_of_columns b (fun i => column b v i), (energy v).unique h⟩

theorem columns_energy (v : Columns ι Y) :
    HasSum (fun i => ‖includeHS b v (b i)‖ ^ 2) (‖v‖ ^ 2) := by
  simpa only [column] using (energy v : HasSum (fun i => ‖v i‖ ^ 2) (‖v‖ ^ 2))

#print axioms energy
#print axioms summation
#print axioms synth_column
#print axioms eq_of_columns
#print axioms column
#print axioms faithful
#print axioms lift
#print axioms columns_energy
end Helmholtz.Instability.P1HS

