import Helmholtz.P1HS
import Helmholtz.Scattering
import Helmholtz.InstabilityAssembly

/-! Section 6, lines 2483–2510 and 2572–2583, C.
Real bilinear operations on actual complex Hilbert–Schmidt spaces.
No finiteness assumption on either Hilbert dimension. -/
noncomputable section

open ContinuousLinearMap Helmholtz.Scattering
open scoped InnerProduct
namespace Helmholtz.Instability.P1HS

variable {ι κ X Y Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  (b : HilbertBasis ι ℂ X)

theorem inclusion_bound (v : Columns ι Y) : ‖includeHS b v‖ ≤ ‖v‖ :=
  (synth b v).opNorm_le_bound (norm_nonneg v) (fun x => (summation b v x).2)

theorem lift_bound {A : X →L[ℂ] Y} {E C : ℝ}
    (h : HasSum (fun i => ‖A (b i)‖ ^ 2) E) (hc : 0 ≤ C) (he : E ≤ C^2) :
    ∃ v : Columns ι Y, includeHS b v = A ∧ ‖v‖ ≤ C := by
  obtain ⟨v,hv,hE⟩ := lift b h
  exact ⟨v,hv,le_of_sq_le_sq (hE.le.trans he) hc⟩

theorem left_exists (A : Y →L[ℂ] Z) (v : Columns ι Y) :
    ∃ w : Columns ι Z, includeHS b w = A ∘L includeHS b v ∧ ‖w‖ ≤ ‖A‖ * ‖v‖ := by
  obtain ⟨E,h,hE⟩ := hs_left b (includeHS b v) A (columns_energy b v)
  exact lift_bound b h (by positivity) (by rw [mul_pow]; exact hE)

theorem right_exists (c : HilbertBasis κ ℂ Y) (A : X →L[ℂ] Y) (v : Columns κ Z) :
    ∃ w : Columns ι Z, includeHS b w = includeHS c v ∘L A ∧ ‖w‖ ≤ ‖A‖ * ‖v‖ := by
  obtain ⟨_,d,_⟩ := exists_hilbertBasis ℂ Z
  obtain ⟨E,h,hE⟩ := hs_right b c d A (includeHS c v) (columns_energy c v)
  exact lift_bound b h (by positivity) (by rw [mul_pow]; exact hE)

theorem ideal : IdealBounds (includeHS (Y := X) b) := by
  refine ⟨faithful b, ?_, ?_⟩
  · intro v A
    obtain ⟨E,h,hE⟩ := hs_right b b b A ((includeHS b v)†)
      (hs_adjoint b b _ (columns_energy b v))
    exact lift_bound b h (by positivity) (by rw [mul_pow]; exact hE)
  · intro A v
    simpa only [star_eq_adjoint, LinearIsometryEquiv.norm_map] using
      (show ∃ w, includeHS b w = star A * includeHS b v ∧ ‖w‖ ≤ ‖star A‖ * ‖v‖ from
        left_exists b (star A) v)

theorem right_action :
    ∃ act : (X →L[ℂ] X) →L[ℝ] Columns ι X →L[ℝ] Columns ι X,
      ∀ A v, includeHS b (act A v) = includeHS b v * A := by
  have h : ∀ (A : X →L[ℂ] X) (v : Columns ι X), ∃ w : Columns ι X,
      includeHS b w = includeHS b v * A ∧ ‖w‖ ≤ ‖A‖ * ‖v‖ := right_exists b b
  choose op hop hnorm using h
  let L := LinearMap.mk₂ ℝ op
    (by intros; apply faithful b; simp only [map_add, hop, mul_add])
    (by intros; apply faithful b; simp only [map_smul, hop, mul_smul_comm])
    (by intros; apply faithful b; simp only [map_add, hop, add_mul])
    (by intros; apply faithful b; simp only [map_smul, hop, smul_mul_assoc])
  exact ⟨L.mkContinuous₂ 1 (by intro A v; rw [one_mul]; exact hnorm A v), hop⟩

theorem left_action :
    ∃ act : (Y →L[ℂ] Z) →L[ℝ] Columns ι Y →L[ℝ] Columns ι Z,
      (∀ A v, includeHS b (act A v) = A ∘L includeHS b v) ∧
      (∀ A v, ‖act A v‖ ≤ ‖A‖ * ‖v‖) := by
  choose op hop hnorm using (left_exists (Y := Y) (Z := Z) b)
  let L := LinearMap.mk₂ ℝ op
    (by intros; apply faithful b; simp only [map_add, hop]; ext; simp)
    (by intros; apply faithful b; simp only [map_smul, hop]; ext; simp)
    (by intros; apply faithful b; simp only [map_add, hop]; ext; simp)
    (by intros; apply faithful b; simp only [map_smul, hop]; ext; simp)
  exact ⟨L.mkContinuous₂ 1 (by intro A v; rw [one_mul]; exact hnorm A v), hop, hnorm⟩

/-- The unscaled pairing in growth_from_spatial, including the sharper
operator-norm estimate on the first factor. -/
theorem pairing :
    ∃ pair : Columns ι Y →L[ℝ] Columns ι Y →L[ℝ] Columns ι X,
      (∀ u v, includeHS b (pair u v) = (includeHS b u)† ∘L includeHS b v) ∧
      (∀ u v, ‖pair u v‖ ≤ ‖includeHS b u‖ * ‖v‖) ∧
      (∀ u v, ‖pair u v‖ ≤ ‖u‖ * ‖v‖) := by
  obtain ⟨act,ha,hbound⟩ := left_action (Y := Y) (Z := X) b
  let adj : (X →L[ℂ] Y) →L[ℝ] (Y →L[ℂ] X) :=
    LinearMap.mkContinuous
      { toFun := fun A => A†
        map_add' := by intros; exact map_add _ _ _
        map_smul' := by
          intro r A
          change (r • A)† = r • A†
          rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul] }
      1 (by intro A; rw [one_mul]; exact (adjoint.norm_map A).le)
  refine ⟨act.comp (adj.comp (includeHS b)), fun u v => ha _ _, ?_, ?_⟩
  · intro u v
    have h := hbound ((includeHS b u)†) v
    rw [LinearIsometryEquiv.norm_map] at h
    exact h
  · intro u v
    have h := hbound ((includeHS b u)†) v
    rw [LinearIsometryEquiv.norm_map] at h
    exact h.trans (mul_le_mul_of_nonneg_right (inclusion_bound b u) (norm_nonneg v))

#print axioms inclusion_bound
#print axioms lift_bound
#print axioms left_exists
#print axioms right_exists
#print axioms ideal
#print axioms right_action
#print axioms left_action
#print axioms pairing
end Helmholtz.Instability.P1HS

