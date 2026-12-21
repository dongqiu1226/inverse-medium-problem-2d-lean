import GraphSeries21

/-! Reconstruct both graph weights by a norm convergent double
series. No summation over dimensions of eigenspaces is needed. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {M : Model ℂ} {a : ℝ} {f : ℂ → Triple}
    {D : Set ℂ} {k : ℕ → ℝ} {A : Op ℂ LocalOp} {p : Transfer ν M a D f}
    {S : SphereChart (Waves ν)} {Q B : Family (Waves ν)}
set_option maxHeartbeats 2000000


theorem block_evaluation {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Z : SphereChart E} (d : Resolution Z) (R : E →L[ℂ] E)
    (h : ℝ) (l : ℕ) (hs : Summable (weightedBlock d R h l))
    (i j : ℕ) (x : E) (hx : x ∈ Z.D i) (y : E) (hy : y ∈ Z.D j) :
    inner ℂ ((∑' u, weightedBlock d R h l u) x) y =
      (graphWeight h i j l : ℂ) * inner ℂ (R x) y := by
  have hsum := (ContinuousLinearMap.apply ℂ E x).hasSum hs.hasSum
  have he := (innerSL ℂ y).hasSum hsum
  have eq : inner ℂ y ((∑' u, weightedBlock d R h l u) x) =
      (graphWeight h i j l : ℂ) * inner ℂ y (R x) := by
    apply he.unique
    convert! hasSum_ite_eq (i,j) ((graphWeight h i j l : ℂ) * inner ℂ y (R x)) using 1
    funext u
    obtain ⟨a,b⟩ := u
    change inner ℂ y (weightedBlock d R h l (a,b) x) = _
    simp only [weightedBlock,smul_apply,inner_smul_right,degreeBlock,comp_apply,
      adjoint_inner_right,(isolate d a).2 i x hx,(isolate d b).2 j y hy]
    by_cases hi : i = a
    · subst a
      by_cases hj : j = b
      · subst b
        simp
      simp [hj,Ne.symm hj]
    simp [hi,Ne.symm hi]
  simpa only [map_mul,Complex.conj_ofReal,inner_conj_symm] using congrArg (starRingEnd ℂ) eq

theorem matrix_to_residual (d : Resolution S) (hk : ∀ n, 1 ≤ k n)
    (hr : ∀ l d : ℕ, ∃ C : ℝ, ∀ n, ∀ i j : ℕ, ∀ x ∈ S.D i, ∀ y ∈ S.D j,
      (1+(i:ℝ)+j)^l * ‖inner ℂ (Q n x) y‖ ≤ C * scale k n ^ d * ‖x‖ * ‖y‖) :
    SemiclassicalResidual S k Q := by
  intro l r
  obtain ⟨C,hC⟩ := hr (2*l+4) r
  refine ⟨(4^l*|C|) * ∑' u, blockWeight u,?_⟩
  intro n
  have hp : 0 < scale k n := inv_pos.mpr (zero_lt_one.trans_le (hk n))
  have hu : scale k n ≤ 1 := inv_le_one_of_one_le₀ (hk n)
  have hb := weighted_estimate d (Q n) hp hu l r (hC n)
  have hs := block_summable.hasSum.mul_left ((4^l*|C|)*scale k n^r)
  exact ⟨_,(tsum_of_norm_bounded hs hb).trans_eq (by ring),
    block_evaluation d (Q n) (scale k n) l (Summable.of_norm_bounded hs.summable hb)⟩

theorem smoothing_to_residual (d : Resolution S) (hk : ∀ n, 1 ≤ k n)
    (hr : SmoothingError S k Q) : SemiclassicalResidual S k Q :=
  matrix_to_residual d hk hr.2

theorem graph_criterion (d : Resolution S) (hk : ∀ n, 1 ≤ k n) :
    SmoothingError S k Q ↔ SemiclassicalResidual S k Q :=
  ⟨smoothing_to_residual d hk,residual_to_smoothing d hk⟩

#print axioms graph_criterion
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
