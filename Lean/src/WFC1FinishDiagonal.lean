import WFC1NextRound
import Helmholtz.P1HS

/-! Bounded diagonal operators, constructed on square-summable
coefficients before choosing any particular eigenvalue or time. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open Helmholtz.Instability.Sphere

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem bounded_coefficients (c : ι → ℂ) {C : ℝ} (hc : 0 ≤ C) (h : ∀ i, ‖c i‖ ≤ C) :
    ∃ T : Columns ι ℂ →L[ℂ] Columns ι ℂ,
      ‖T‖ ≤ C ∧ ∀ (u : Columns ι ℂ) i, T u i = c i * u i := by
  let F (u : Columns ι ℂ) (i : ι) := c i * u i
  have hF (u : Columns ι ℂ) (i : ι) : ‖F u i‖^2 ≤ C^2*‖u i‖^2 := by
    unfold F
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h i) 2) (sq_nonneg _)
  have hmem (u : Columns ι ℂ) : Memℓp (F u) 2 := by
    have hs := Summable.of_nonneg_of_le (fun i => sq_nonneg ‖F u i‖) (hF u)
      ((Helmholtz.Instability.P1HS.energy u).mul_left (C^2)).summable
    apply memℓp_gen
    simpa using hs
  let L : Columns ι ℂ →ₗ[ℂ] Columns ι ℂ := {
    toFun := fun u => ⟨F u,hmem u⟩
    map_add' := by
      intro u v
      apply lp.ext
      funext i
      change c i * (u i+v i) = c i*u i+c i*v i
      ring
    map_smul' := by
      intro a u
      apply lp.ext
      funext i
      change c i*(a*u i) = a*(c i*u i)
      ring }
  have hbound (u) : ‖L u‖ ≤ C * ‖u‖ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow]
    exact hasSum_le (hF u) (Helmholtz.Instability.P1HS.energy (L u)) ((Helmholtz.Instability.P1HS.energy u).mul_left (C^2))
  exact ⟨L.mkContinuous C hbound,opNorm_le_bound _ hc hbound,fun _ _ => rfl⟩

theorem basis_diagonal (b : HilbertBasis ι ℂ E) (c : ι → ℂ)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ i, ‖c i‖ ≤ C) :
    ∃ T : E →L[ℂ] E, ‖T‖ ≤ C ∧
      (∀ u i, b.repr (T u) i = c i * b.repr u i) ∧ ∀ i, T (b i) = c i • b i := by
  obtain ⟨D,hd,he⟩ := bounded_coefficients c hc h
  let T : E →L[ℂ] E := b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (D.comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)
  have hT (u : E) : T u = b.repr.symm (D (b.repr u)) := rfl
  have ht (u i) : b.repr (T u) i = c i * b.repr u i := by
    rw [hT,b.repr.apply_symm_apply,he]
  refine ⟨T,opNorm_le_bound _ hc ?_,ht,?_⟩
  · intro u
    rw [hT,LinearIsometryEquiv.norm_map]
    exact (D.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans_eq (by rw [b.repr.norm_map]))
  intro i
  apply b.repr.injective
  apply lp.ext
  funext j
  rw [ht,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases heq : j = i
  · rw [heq]
  simp [b.repr_self,lp.single_apply,heq,Ne.symm heq]

#print axioms basis_diagonal
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
