import DegreeBlock21

/-! Reverse the passage from graph remainders to rapid matrix elements.
Two powers in each degree are reserved for absolute convergence. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : SphereChart E}
set_option maxHeartbeats 2000000


def degreeWeight (i : ℕ) : ℝ := 1/((i:ℝ)+1)^2
def blockWeight (u : ℕ × ℕ) := degreeWeight u.1 * degreeWeight u.2

theorem block_summable : Summable blockWeight := by
  have hs : Summable degreeWeight := by
    convert! (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num) using 1
    funext i
    rw [degreeWeight,Real.rpow_two,sq_abs]
  exact hs.mul_of_nonneg hs (fun i => by unfold degreeWeight; positivity)
    (fun i => by unfold degreeWeight; positivity)

theorem weight_comparison {h : ℝ} (hp : 0 < h) (hu : h ≤ 1) (i j l : ℕ) :
    graphWeight h i j l * (((i:ℝ)+1)^2 * ((j:ℝ)+1)^2) ≤
      4^l * (1+(i:ℝ)+j)^(2*l+4) := by
  let X := 1+(i:ℝ)+j
  have hX : 0 < X := by unfold X; positivity
  have hi : 1+h*((i:ℝ)+1/2) ≤ 2*X := by
    have h' := mul_le_mul_of_nonneg_right hu (show 0 ≤ (i:ℝ)+1/2 by positivity)
    unfold X
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hj : 1+h*((j:ℝ)+1/2) ≤ 2*X := by
    have h' := mul_le_mul_of_nonneg_right hu (show 0 ≤ (j:ℝ)+1/2 by positivity)
    unfold X
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hi' : (i:ℝ)+1 ≤ X := by unfold X; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hj' : (j:ℝ)+1 ≤ X := by unfold X; linarith [Nat.cast_nonneg (α:=ℝ) i]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity)
    (mul_le_mul hi hj (by positivity) (by positivity)) l)
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hi' 2) (pow_le_pow_left₀ (by positivity) hj' 2)
      (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  change _ = 4^l * X^(2*l+4)
  rw [pow_add,pow_mul,show 2*X*(2*X) = 4*X^2 by ring,mul_pow]
  ring

def weightedBlock (d : Resolution S) (R : E →L[ℂ] E)
    (h : ℝ) (l : ℕ) (u : ℕ × ℕ) :=
  (graphWeight h u.1 u.2 l : ℂ) • degreeBlock d R u.1 u.2

theorem weighted_estimate (d : Resolution S) (R : E →L[ℂ] E)
    {h : ℝ} (hp : 0 < h) (hu : h ≤ 1) (l r : ℕ) {C : ℝ}
    (he : ∀ i j : ℕ, ∀ x ∈ S.D i, ∀ y ∈ S.D j,
      (1+(i:ℝ)+j)^(2*l+4) * ‖inner ℂ (R x) y‖ ≤ C*h^r*‖x‖*‖y‖)
    (u : ℕ × ℕ) :
    ‖weightedBlock d R h l u‖ ≤ (4^l*|C|)*h^r*blockWeight u := by
  obtain ⟨i,j⟩ := u
  let X := (1+(i:ℝ)+j)^(2*l+4)
  have hX : 0 < X := by unfold X; positivity
  have bound : ‖degreeBlock d R i j‖ ≤ |C| * h^r/X := by
    apply block_bound d (by positivity)
    intro x hx y hy
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hX,mul_comm]
    exact (he i j x hx y hy).trans (by gcongr; exact le_abs_self _)
  have hg : 0 ≤ graphWeight h i j l := by unfold graphWeight; positivity
  change ‖(graphWeight h i j l : ℂ) • degreeBlock d R i j‖ ≤ _
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hg]
  refine (mul_le_mul_of_nonneg_left bound hg).trans ?_
  have ha : graphWeight h i j l / X ≤ 4^l * blockWeight (i,j) := by
    simp only [blockWeight,degreeWeight]
    rw [div_mul_div_comm,one_mul,mul_one_div,div_le_div_iff₀ hX (by positivity)]
    exact weight_comparison hp hu i j l
  exact (le_of_eq (show graphWeight h i j l * (|C| * h^r/X) = graphWeight h i j l / X * (|C| * h^r) by ring)).trans
    ((mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq (by ring))

#print axioms weighted_estimate
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
