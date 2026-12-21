import Mathlib

/- A qualitative local H² statement suffices on fixed pairs of disks.
The target is a Banach space of restrictions on the inner disk. A global
representative on the plane is not unique and cannot be used as this target. -/
noncomputable section
namespace Helmholtz.InteriorGraph
open Filter Topology

variable {X Z Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Closed graph argument for the restriction with values in the stronger space. -/
-- Paper Lemma 3.1, lines 573–623. Classification C (proof for this application).
theorem continuous_lift (i : Z →L[ℂ] Y) (hi : Function.Injective i)
    (r : X →L[ℂ] Y) (hex : ∀ x, ∃ z, i z = r x) :
    ∃ L : X →L[ℂ] Z, ∀ x, i (L x) = r x := by
  choose f hf using hex
  let g : X →ₗ[ℂ] Z :=
    { toFun := f
      map_add' := fun x y => hi (by rw [map_add, hf, hf, hf, map_add])
      map_smul' := fun c x => hi (by simp only [RingHom.id_apply, map_smul, hf]) }
  have he (x : X) : i (g x) = r x := hf x
  have hc : Continuous g := by
    apply g.continuous_of_seq_closed_graph
    intro u x y hu hv
    apply hi
    rw [he]
    have h₁ : Tendsto (fun n => i (g (u n))) atTop (𝓝 (i y)) :=
      (i.continuous.tendsto _).comp hv
    have h₂ : Tendsto (fun n => i (g (u n))) atTop (𝓝 (r x)) := by
      simp only [he]
      exact (r.continuous.tendsto _).comp hu
    exact tendsto_nhds_unique h₁ h₂
  exact ⟨⟨g, hc⟩, he⟩

section
variable {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup Q] [Module ℂ Q]

/-- The weak Laplacian need not be continuous with values in L². -/
-- Paper Lemma 3.1, lines 573–623. Classification C (proof for this application).
theorem closed_equation (A ι : H →ₗ[ℂ] Q) (tests : Set (Q →ₗ[ℂ] ℂ))
    (separate : ∀ x y, (∀ ψ ∈ tests, ψ x = ψ y) → x = y)
    (pairs : ∀ ψ ∈ tests, Continuous (fun x => ψ (A x)) ∧ Continuous (fun y => ψ (ι y))) :
    IsClosed {p : H × H | A p.1 = ι p.2} := by
  have he : {p : H × H | A p.1 = ι p.2} =
      ⋂ ψ : ↥tests, {p : H × H | ψ.val (A p.1) = ψ.val (ι p.2)} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun h ψ => congrArg ψ.val h, fun h => separate _ _ fun ψ hψ => h ⟨ψ, hψ⟩⟩
  rw [he]
  apply isClosed_iInter
  intro ψ
  obtain ⟨h₁, h₂⟩ := pairs ψ.val ψ.property
  exact isClosed_eq (h₁.comp continuous_fst) (h₂.comp continuous_snd)

/-- L is defined on the product to allow holomorphic composition. Its value
off the distributional graph is never used in the PDE. -/
-- Paper Lemma 3.1, lines 573–623. Classification C (proof for this application).
theorem disk_lift (A ι : H →ₗ[ℂ] Q)
    (closed : IsClosed {p : H × H | A p.1 = ι p.2})
    (r : H →L[ℂ] Y) (i : Z →L[ℂ] Y) (hi : Function.Injective i)
    (interior : ∀ x y, A x = ι y → ∃ z, i z = r x) :
    ∃ L : (H × H) →L[ℂ] Z, ∀ x y, A x = ι y →
      i (L (x,y)) = r x ∧ ‖L (x,y)‖ ≤ ‖L‖ * (‖x‖ + ‖y‖) := by
  let E := WithLp 2 (H × H)
  let e : E ≃L[ℂ] H × H := WithLp.prodContinuousLinearEquiv 2 ℂ H H
  let K : Submodule ℂ E :=
    { carrier := {p | A (e p).1 = ι (e p).2}
      zero_mem' := by simp
      add_mem' := by
        intro p q hp hq
        change A (e p).1 = ι (e p).2 at hp
        change A (e q).1 = ι (e q).2 at hq
        change A (e (p+q)).1 = ι (e (p+q)).2
        rw [map_add]
        change A ((e p).1 + (e q).1) = ι ((e p).2 + (e q).2)
        rw [map_add, map_add, hp, hq]
      smul_mem' := by
        intro c p hp
        change A (e p).1 = ι (e p).2 at hp
        change A (e (c • p)).1 = ι (e (c • p)).2
        rw [map_smul]
        change A (c • (e p).1) = ι (c • (e p).2)
        rw [map_smul, map_smul, hp] }
  have hK : IsClosed (K : Set E) := closed.preimage e.continuous
  letI : CompleteSpace K := completeSpace_coe_iff_isComplete.mpr hK.isComplete
  let rK : K →L[ℂ] Y := r.comp ((ContinuousLinearMap.fst ℂ H H).comp
    (e.toContinuousLinearMap.comp K.subtypeL))
  obtain ⟨l, hl⟩ := continuous_lift i hi rK
    (fun p => interior (e p.val).1 (e p.val).2 p.property)
  let L := l.comp (K.orthogonalProjectionOnto.comp e.symm.toContinuousLinearMap)
  refine ⟨L, ?_⟩
  intro x y hxy
  have hk : e.symm (x,y) ∈ K := by
    change A (e (e.symm (x,y))).1 = ι (e (e.symm (x,y))).2
    rw [e.apply_symm_apply]
    exact hxy
  let p : K := ⟨e.symm (x,y), hk⟩
  constructor
  · change i (l (K.orthogonalProjectionOnto p.val)) = r x
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self p, hl]
    change r (e (e.symm (x,y))).1 = r x
    rw [e.apply_symm_apply]
  · refine (L.le_opNorm (x,y)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    change max ‖x‖ ‖y‖ ≤ ‖x‖ + ‖y‖
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

#print axioms continuous_lift
#print axioms closed_equation
#print axioms disk_lift
end
end Helmholtz.InteriorGraph
end
