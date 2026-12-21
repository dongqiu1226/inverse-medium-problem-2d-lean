import WFC1FinishDiagonal

/-! Group the orthonormal columns by degree. A bounded multiplier of
the degree simultaneously gives an eigenvalue on the finite-dimensional
range and the required identity after projection. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open Helmholtz.Instability.Sphere

abbrev Index := Σ j : ℕ, Fin (2*j+1)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis Index ℂ E)

def degreePart (j : ℕ) : E →L[ℂ] E :=
  ∑ m : Fin (2*j+1), (innerSL ℂ (b ⟨j,m⟩)).smulRight (b ⟨j,m⟩)

theorem degree_apply (j : ℕ) (u : E) :
    degreePart b j u = ∑ m : Fin (2*j+1), b.repr u ⟨j,m⟩ • b ⟨j,m⟩ := by
  rw [degreePart,ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro m _
  rw [b.repr_apply_apply]
  rfl

def degreeSpace (j : ℕ) : Submodule ℂ E := LinearMap.range (degreePart b j).toLinearMap

theorem degree_mem (j : ℕ) (u : E) : degreePart b j u ∈ degreeSpace b j := ⟨u,rfl⟩

theorem degree_sum (u : E) : HasSum (fun j => degreePart b j u) u := by
  have hs := b.hasSum_repr u
  refine hs.sigma ?_
  intro j
  rw [degree_apply]
  exact hasSum_fintype _

theorem degree_eigen {T : E →L[ℂ] E} {c : ℕ → ℂ}
    (h : ∀ a : Index, T (b a) = c a.1 • b a) (j : ℕ) (u : E) (hu : u ∈ degreeSpace b j) :
    T u = c j • u := by
  obtain ⟨w,rfl⟩ := hu
  change T (degreePart b j w) = c j • degreePart b j w
  rw [degree_apply,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [map_smul,h,smul_comm]

def indexAt (j m : ℕ) : Index :=
  ⟨j,⟨m % (2*j+1),Nat.mod_lt _ (Nat.succ_pos _)⟩⟩

theorem indexAt_val (j : ℕ) (m : Fin (2*j+1)) : indexAt j m.val = ⟨j,m⟩ := by
  simp [indexAt,Nat.mod_eq_of_lt m.isLt]

def columnAt (j m : ℕ) : E →L[ℂ] ℂ := innerSL ℂ (b (indexAt j m))

theorem degree_separate (j : ℕ) (u v : E)
    (h : ∀ m, columnAt b j m u = columnAt b j m v) :
    degreePart b j u = degreePart b j v := by
  rw [degree_apply,degree_apply]
  apply Finset.sum_congr rfl
  intro m _
  rw [b.repr_apply_apply,b.repr_apply_apply]
  have he := h m.val
  rw [columnAt,indexAt_val] at he
  exact congrArg (fun c : ℂ => c • b ⟨j,m⟩) he

theorem degree_diagonal (c : ℕ → ℂ) (C : ℝ) (hc : 0 ≤ C) (h : ∀ j, ‖c j‖ ≤ C) :
    ∃ T : E →L[ℂ] E, ‖T‖ ≤ C ∧ (∀ j, ∀ u ∈ degreeSpace b j, T u = c j • u) ∧
      ∀ j w, degreePart b j (T w) = c j • degreePart b j w := by
  obtain ⟨T,ht,he,ha⟩ := basis_diagonal b (fun a => c a.1) hc (fun a => h a.1)
  refine ⟨T,ht,degree_eigen b (c:=c) ha,?_⟩
  intro j w
  rw [degree_apply,degree_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [he,mul_smul]

#print axioms degree_sum
#print axioms degree_diagonal
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
