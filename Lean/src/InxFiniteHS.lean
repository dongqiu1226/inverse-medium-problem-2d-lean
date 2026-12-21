import Mathlib

/-!
TeX 1453 and 2505–2506. Hilbert–Schmidt control by finite orthonormal
families. Finiteness is explicit, so the default value of a real sSup
on an unbounded set is never used to infer a bound. This also allows
right composition by an isometry without choosing an eigenbasis.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate

namespace Helmholtz.AngularHS

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def UnitFamily {n : ℕ} (e : Fin n → E) : Prop :=
  ∀ i j, inner ℂ (e i) (e j) = if i = j then 1 else 0

def columnMass {n : ℕ} (T : E →L[ℂ] F) (e : Fin n → E) :=
  ∑ i, ‖T (e i)‖^2

def energies (T : E →L[ℂ] F) : Set ℝ :=
  {r | ∃ n : ℕ, ∃ e : Fin n → E, UnitFamily e ∧ columnMass T e = r}

def FiniteHS (T : E →L[ℂ] F) : Prop := BddAbove (energies T)

def hsNorm (T : E →L[ℂ] F) := Real.sqrt (sSup (energies T))

theorem zero_energy (T : E →L[ℂ] F) : 0 ∈ energies T := by
  refine ⟨0,fun i ↦ Fin.elim0 i,?_,?_⟩
  · intro i
    exact Fin.elim0 i
  · simp [columnMass]

theorem available (T : E →L[ℂ] F) : (energies T).Nonempty := ⟨0,zero_energy T⟩

theorem column_bound {T : E →L[ℂ] F} (h : FiniteHS T)
    {n : ℕ} {e : Fin n → E} (he : UnitFamily e) :
    columnMass T e ≤ hsNorm T ^ 2 := by
  have h₀ : 0 ≤ sSup (energies T) := le_csSup h (zero_energy T)
  rw [hsNorm,Real.sq_sqrt h₀]
  exact le_csSup h ⟨n,e,he,rfl⟩

theorem bound_of_columns {T : E →L[ℂ] F} {C : ℝ}
    (h : ∀ (n : ℕ) (e : Fin n → E), UnitFamily e → columnMass T e ≤ C) :
    FiniteHS T ∧ hsNorm T ≤ Real.sqrt C := by
  have hb : ∀ y ∈ energies T, y ≤ C := by
    rintro _ ⟨n,e,he,rfl⟩
    exact h n e he
  exact ⟨⟨C,fun _ hy ↦ hb _ hy⟩,Real.sqrt_le_sqrt (csSup_le (available T) hb)⟩

theorem hs_nonneg (T : E →L[ℂ] F) : 0 ≤ hsNorm T := Real.sqrt_nonneg _

theorem norm_sq_as_inner (x : E) : ((‖x‖^2:ℝ):ℂ) = inner ℂ x x := by
  rw [inner_self_eq_norm_sq_to_K]
  simp

def projected {n : ℕ} (e : Fin n → E) (x : E) :=
  ∑ i, inner ℂ (e i) x • e i

theorem projected_row {n : ℕ} {e : Fin n → E} (he : UnitFamily e)
    (x : E) (j : Fin n) :
    inner ℂ (e j) (projected e x) = inner ℂ (e j) x := by
  unfold projected
  rw [inner_sum]
  unfold UnitFamily at he
  simp [inner_smul_right, he]

theorem projected_sq {n : ℕ} {e : Fin n → E} (he : UnitFamily e) (x : E) :
    ‖projected e x‖^2 = ∑ i, ‖inner ℂ (e i) x‖^2 := by
  apply Complex.ofReal_injective
  rw [norm_sq_as_inner,Complex.ofReal_sum]
  let y := projected e x
  change inner ℂ (∑ i, inner ℂ (e i) x • e i) y = _
  rw [sum_inner]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [inner_smul_left,show inner ℂ (e i) y = inner ℂ (e i) x from projected_row he x i,
    mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem projection_cuts {n : ℕ} {e : Fin n → E} (he : UnitFamily e) (x : E) :
    inner ℂ (projected e x) x = inner ℂ (projected e x) (projected e x) := by
  let y := projected e x
  change inner ℂ (∑ i, inner ℂ (e i) x • e i) x =
    inner ℂ (∑ i, inner ℂ (e i) x • e i) y
  rw [sum_inner,sum_inner]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [inner_smul_left,inner_smul_left]
  exact congrArg _ (projected_row he x i).symm

theorem bessel {n : ℕ} {e : Fin n → E} (he : UnitFamily e) (x : E) :
    ∑ i, ‖inner ℂ (e i) x‖^2 ≤ ‖x‖^2 := by
  rw [← projected_sq he]
  have h := norm_inner_le_norm (𝕜 := ℂ) (projected e x) x
  rw [projection_cuts he,← norm_sq_as_inner,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)] at h
  nlinarith [sq_nonneg (‖projected e x‖ - ‖x‖)]

theorem bessel_right {n : ℕ} {e : Fin n → E} (he : UnitFamily e) (x : E) :
    ∑ i, ‖inner ℂ x (e i)‖^2 ≤ ‖x‖^2 := by
  have h (i : Fin n) : ‖inner ℂ x (e i)‖ = ‖inner ℂ (e i) x‖ := by
    rw [← inner_conj_symm,Complex.norm_conj]
  simp_rw [h]
  exact bessel he x

def Preserves (U : G →L[ℂ] E) : Prop :=
  ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y

theorem right_action {T : E →L[ℂ] F} {U : G →L[ℂ] E}
    (ht : FiniteHS T) (hu : Preserves U) :
    FiniteHS (T.comp U) ∧ hsNorm (T.comp U) ≤ hsNorm T := by
  have h := bound_of_columns (T := T.comp U) (C := hsNorm T ^ 2)
    (fun n e he ↦ column_bound ht (e := U ∘ e) (fun i j ↦ (hu _ _).trans (he i j)))
  rw [Real.sqrt_sq (hs_nonneg T)] at h
  exact h

theorem left_action {T : E →L[ℂ] F} (ht : FiniteHS T) (A : F →L[ℂ] G) :
    FiniteHS (A.comp T) ∧ hsNorm (A.comp T) ≤ ‖A‖ * hsNorm T := by
  have h {n : ℕ} {e : Fin n → E} (he : UnitFamily e) :
      columnMass (A.comp T) e ≤ (‖A‖ * hsNorm T)^2 := by
    calc
      _ ≤ ∑ i, ‖A‖^2 * ‖T (e i)‖^2 := by
        refine Finset.sum_le_sum ?_
        intro i _
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) _
      _ ≤ _ := by
        rw [← Finset.mul_sum,mul_pow]
        exact mul_le_mul_of_nonneg_left (column_bound ht he) (sq_nonneg _)
  have he := bound_of_columns (T := A.comp T) (fun _ _ hf ↦ h hf)
  rw [Real.sqrt_sq (mul_nonneg (norm_nonneg A) (hs_nonneg T))] at he
  exact he

theorem right_inverse_action {T : E →L[ℂ] F} {U : G →L[ℂ] E} {V : E →L[ℂ] G}
    (ht : FiniteHS T) (hu : Preserves U) (hv : Preserves V) (hd : ∀ x, U (V x) = x) :
    hsNorm (T.comp U) = hsNorm T := by
  obtain ⟨h₁,h₂⟩ := right_action ht hu
  have he : (T.comp U).comp V = T := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply,hd]
  have h₃ := (right_action h₁ hv).2
  rw [he] at h₃
  exact le_antisymm h₂ h₃

#print axioms zero_energy
#print axioms available
#print axioms column_bound
#print axioms bound_of_columns
#print axioms hs_nonneg
#print axioms norm_sq_as_inner
#print axioms projected_row
#print axioms projected_sq
#print axioms projection_cuts
#print axioms bessel
#print axioms bessel_right
#print axioms right_action
#print axioms left_action
#print axioms right_inverse_action

end Helmholtz.AngularHS
end
