import MultiplierIdeal21

/-! Build the individual degree projections from the abstract resolution.
Self-adjointness of these projections is unnecessary in the block bounds. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : SphereChart E}
set_option maxHeartbeats 2000000


omit [CompleteSpace E] in
theorem isolate (d : Resolution S) (i : ℕ) :
    ‖d.mode i‖ ≤ 1 ∧ ∀ j, ∀ x ∈ S.D j, d.mode i x = if j = i then x else 0 := by
  let c : ℕ → ℂ := fun j => if j = i then 1 else 0
  obtain ⟨P,hP,he,hm⟩ := d.diagonal c 1 zero_le_one
    (fun j => by by_cases hh : j = i <;> simp [c,hh])
  have eq : P = d.mode i := by
    apply ContinuousLinearMap.ext
    intro x
    have hx := (d.synthesis (P x)).tsum_eq.symm
    rw [hx,tsum_eq_single i,hm]
    · simp [c]
    intro j hj
    rw [hm]
    simp [c,hj]
  rw [← eq]
  exact ⟨hP,fun j x hx => by rw [he j x hx]; by_cases h : j = i <;> simp [c,h]⟩

def degreeBlock (d : Resolution S) (R : E →L[ℂ] E) (i j : ℕ) :=
  (adjoint (d.mode j)).comp (R.comp (d.mode i))

theorem block_bound (d : Resolution S) {R : E →L[ℂ] E} {i j : ℕ} {C : ℝ}
    (hp : 0 ≤ C) (h : ∀ x ∈ S.D i, ∀ y ∈ S.D j,
      ‖inner ℂ (R x) y‖ ≤ C * ‖x‖ * ‖y‖) :
    ‖degreeBlock d R i j‖ ≤ C := by
  let T := degreeBlock d R i j
  have contraction (m) (x : E) : ‖d.mode m x‖ ≤ ‖x‖ :=
    ((d.mode m).le_opNorm x).trans
      ((mul_le_mul_of_nonneg_right (isolate d m).1 (norm_nonneg _)).trans_eq (one_mul _))
  apply ContinuousLinearMap.opNorm_le_bound _ hp
  intro x
  by_cases ht : T x = 0
  · change ‖T x‖ ≤ _
    rw [ht,norm_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr ht)
  change ‖T x‖ * ‖T x‖ ≤ _
  rw [← pow_two,show ‖T x‖^2 = ‖inner ℂ (T x) (T x)‖ by simp [inner_self_eq_norm_sq_to_K]]
  have eq : inner ℂ (T x) (T x) = inner ℂ (R (d.mode i x)) (d.mode j (T x)) :=
    adjoint_inner_left (d.mode j) (T x) (R (d.mode i x))
  rw [eq]
  exact (h _ (d.degree i x) _ (d.degree j (T x))).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (contraction i x) hp) (contraction j (T x))
      (norm_nonneg _) (by positivity))

#print axioms block_bound
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
