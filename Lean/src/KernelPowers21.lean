import PolynomialBlocks21

/-! For a smooth kernel the separate powers of the two sphere
Laplacians can be moved onto the two harmonic probes. Estimates for
the sum on the product sphere suffice, with arbitrary polynomial cost
at each fixed order. -/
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


def lapWeight (i j : ℕ) : ℝ :=
  1 + (i:ℝ)*((i:ℝ)+1) + (j:ℝ)*((j:ℝ)+1)

def KernelPowers (A : Op ℂ LocalOp) (p : Transfer ν M a D f)
    (S : SphereChart (Waves ν)) (k : ℕ → ℝ) :=
  ∀ φ s K, Supported M D φ s K → ∀ l : ℕ, ∃ m : ℕ, ∃ C ≥ (0:ℝ), ∀ n,
    ∃ T : Waves ν →L[ℂ] Waves ν, ‖T‖ ≤ C*k n^m ∧
      ∀ i j : ℕ, ∀ x ∈ S.D i, ∀ y ∈ S.D j,
      inner ℂ (T x) y =
        (lapWeight i j ^ l : ℝ) • inner ℂ (packed A p k φ s n x) y

theorem growth_of_powers (h : KernelPowers A p S k) :
    TestGrowth A p S k := by
  intro φ s K hs l
  obtain ⟨m,C,hc,est⟩ := h φ s K hs l
  refine ⟨m,C,hc,?_⟩
  intro n
  obtain ⟨T,hT,hEq⟩ := est n
  intro i j x hx y hy
  have hp : 0 ≤ lapWeight i j := by unfold lapWeight; positivity
  have hd : 1+(i:ℝ)+j ≤ lapWeight i j := by
    unfold lapWeight
    nlinarith [sq_nonneg (i:ℝ),sq_nonneg (j:ℝ)]
  have b := norm_inner_le_norm (T x) y (𝕜:=ℂ)
  rw [hEq i j x hx y hy,norm_smul,Real.norm_of_nonneg (pow_nonneg hp _)] at b
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd l) (norm_nonneg _)).trans
    (b.trans (mul_le_mul_of_nonneg_right ((T.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) (norm_nonneg _)))

theorem ideal_of_powers (d : Resolution S) (hk : ∀ n, 1 ≤ k n)
    (h : KernelPowers A p S k) : ResidualIdeal A p S k :=
  ideal_of_growth d hk (growth_of_powers h)

#print axioms ideal_of_powers
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
