import BlockMoment21

/-! Polynomial growth of each fixed kernel seminorm suffices to
preserve all smoothing estimates. The rate of polynomial growth can
depend on the symbol sequence and on the derivative order. -/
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


def PolynomialBlocks (S : SphereChart (Waves ν)) (k : ℕ → ℝ) (Q : Family (Waves ν)) :=
  ∀ l : ℕ, ∃ m : ℕ, ∃ C ≥ (0:ℝ), ∀ n, MatrixBound S (Q n) l (C * k n ^ m)

def TestGrowth (A : Op ℂ LocalOp) (p : Transfer ν M a D f)
    (S : SphereChart (Waves ν)) (k : ℕ → ℝ) :=
  ∀ φ s K, Supported M D φ s K → PolynomialBlocks S k (packed A p k φ s)

theorem rapid_bound (hk : ∀ n, 1 ≤ k n) (hr : SmoothingError S k Q) (l r : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ n, MatrixBound S (Q n) l (C * scale k n ^ r) := by
  obtain ⟨C,hC⟩ := hr.2 l r
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro n i j x hx y hy
  have hp : 0 < scale k n := inv_pos.mpr (zero_lt_one.trans_le (hk n))
  exact (hC n i j x hx y hy).trans (by gcongr; exact le_abs_self _)

theorem admissible_growth (hk : ∀ n, 1 ≤ k n)
    (h : TestGrowth A p S k) (hq : (calculus A p S k).admissible Q) :
    PolynomialBlocks S k Q := by
  obtain ⟨_,s,φ,K,hs,hr⟩ := hq
  intro l
  obtain ⟨m,C,hc,hC⟩ := h φ s K hs l
  obtain ⟨D,hd,hD⟩ := rapid_bound hk hr l 0
  refine ⟨m,C+D,add_nonneg hc hd,?_⟩
  intro n i j x hx y hy
  let U := packed A p k φ s
  have hn : inner ℂ (Q n x) y = inner ℂ (U n x) y + inner ℂ ((Q-U) n x) y := by
    rw [Pi.sub_apply,sub_apply,inner_sub_left]
    abel
  rw [hn]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [mul_add,add_mul,add_mul,add_mul]
  refine add_le_add (hC n i j x hx y hy) ((hD n i j x hx y hy).trans ?_)
  rw [pow_zero,mul_one]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hd (one_le_pow₀ (hk n))) (norm_nonneg _)) (norm_nonneg _)

theorem product_decay (d : Resolution S) (hk : ∀ n, 1 ≤ k n)
    (hq : PolynomialBlocks S k Q) (hr : SmoothingError S k B) :
    SmoothingError S k (after Q B) ∧ SmoothingError S k (after B Q) := by
  have both (l r : ℕ) : ∃ C : ℝ, ∀ n,
      MatrixBound S (after Q B n) l (C * scale k n ^ r) ∧
      MatrixBound S (after B Q n) l (C * scale k n ^ r) := by
    obtain ⟨m,C,hc,hC⟩ := hq (l+2)
    obtain ⟨D,hd,hD⟩ := rapid_bound hk hr (l+2) (r+m)
    refine ⟨C*D*mass^2,?_⟩
    intro n
    have hp := zero_lt_one.trans_le (hk n)
    have h' : 0 < scale k n := inv_pos.mpr hp
    have he : C*k n^m * (D*scale k n^(r+m)) * mass^2 = C*D*mass^2 * scale k n^r := by
      rw [pow_add,show scale k n ^ m = (k n ^ m)⁻¹ by simp only [scale,inv_pow]]
      field_simp
    have h1 := moment_product d (by positivity) (by positivity) (hC n) (hD n)
    have h2 := moment_product d (by positivity) (by positivity) (hD n) (hC n)
    rw [he] at h1
    rw [mul_comm (D*scale k n^(r+m)),he] at h2
    exact ⟨h1,h2⟩
  constructor
  · apply residual_to_smoothing d hk
    apply matrix_to_residual d hk
    intro l r
    obtain ⟨C,hC⟩ := both l r
    exact ⟨C,fun n => (hC n).1⟩
  apply residual_to_smoothing d hk
  apply matrix_to_residual d hk
  intro l r
  obtain ⟨C,hC⟩ := both l r
  exact ⟨C,fun n => (hC n).2⟩

theorem ideal_of_growth (d : Resolution S) (hk : ∀ n, 1 ≤ k n)
    (h : TestGrowth A p S k) : ResidualIdeal A p S k :=
  fun _ _ hq hr => product_decay d hk (admissible_growth hk h hq) hr

#print axioms ideal_of_growth
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
