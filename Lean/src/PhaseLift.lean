import PhaseDifference

/-!
Lemma 5.4, single frequency. The finite-difference coefficients are
integers, so a circular defect is propagated without selecting a branch.
A diagonal zero then fixes the branch on the whole connected box.
-/
noncomputable section
namespace Helmholtz.Simple.PhaseLift
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

theorem difference_formula (f : ℝ → ℝ) :
    f 0 = 5*f 1 - 10*f 2 + 10*f 3 - 5*f 4 + f 5 - diff 5 f 0 := by
  norm_num [diff]
  ring

def sample (f : ℝ → ℝ) : ℝ :=
  (gap (f 1))^2 + (gap (f 2))^2 + (gap (f 3))^2 +
  (gap (f 4))^2 + (gap (f 5))^2

theorem propagate {f : ℝ → ℝ} {B : ℝ} (hj : Jet f B) :
    gap (f 0) ≤ 5 * gap (f 1) + 10 * gap (f 2) + 10 * gap (f 3) +
      5 * gap (f 4) + gap (f 5) + B := by
  rw [difference_formula f]
  have h₁ : gap (5*f 1) ≤ 5 * gap (f 1) := by simpa using gap_mul 5 (f 1)
  have h₂ : gap (10*f 2) ≤ 10 * gap (f 2) := by simpa using gap_mul 10 (f 2)
  have h₃ : gap (10*f 3) ≤ 10 * gap (f 3) := by simpa using gap_mul 10 (f 3)
  have h₄ : gap (5*f 4) ≤ 5 * gap (f 4) := by simpa using gap_mul 5 (f 4)
  refine (gap_sub _ _).trans (add_le_add ?_ ((gap_upper _).trans (fifth hj)))
  refine (gap_add _ _).trans (add_le_add ?_ le_rfl)
  refine (gap_sub _ _).trans (add_le_add ?_ h₄)
  refine (gap_add _ _).trans (add_le_add ?_ h₃)
  exact (gap_sub _ _).trans (add_le_add h₁ h₂)

theorem force_samples {f : ℝ → ℝ} {B : ℝ} (hj : Jet f B) (hB : B ≤ 1/2)
    (hf : 1 ≤ gap (f 0)) : 1 ≤ 3844 * sample f := by
  have h := propagate hj
  have h₁ : gap (f 1) ≤ Real.sqrt (sample f) :=
    Real.le_sqrt_of_sq_le (by unfold sample; nlinarith [sq_nonneg (gap (f 2)), sq_nonneg (gap (f 3)),sq_nonneg (gap (f 4)),sq_nonneg (gap (f 5))])
  have h₂ : gap (f 2) ≤ Real.sqrt (sample f) :=
    Real.le_sqrt_of_sq_le (by unfold sample; nlinarith [sq_nonneg (gap (f 1)), sq_nonneg (gap (f 3)),sq_nonneg (gap (f 4)),sq_nonneg (gap (f 5))])
  have h₃ : gap (f 3) ≤ Real.sqrt (sample f) :=
    Real.le_sqrt_of_sq_le (by unfold sample; nlinarith [sq_nonneg (gap (f 1)), sq_nonneg (gap (f 2)),sq_nonneg (gap (f 4)),sq_nonneg (gap (f 5))])
  have h₄ : gap (f 4) ≤ Real.sqrt (sample f) :=
    Real.le_sqrt_of_sq_le (by unfold sample; nlinarith [sq_nonneg (gap (f 1)), sq_nonneg (gap (f 2)),sq_nonneg (gap (f 3)),sq_nonneg (gap (f 5))])
  have h₅ : gap (f 5) ≤ Real.sqrt (sample f) :=
    Real.le_sqrt_of_sq_le (by unfold sample; nlinarith [sq_nonneg (gap (f 1)), sq_nonneg (gap (f 2)),sq_nonneg (gap (f 3)),sq_nonneg (gap (f 4))])
  have h₆ : 1 ≤ 62 * Real.sqrt (sample f) := by linarith
  have h₇ := pow_le_pow_left₀ zero_le_one h₆ 2
  rw [mul_pow,Real.sq_sqrt (by unfold sample; positivity)] at h₇
  norm_num at h₇
  exact h₇

abbrev Phase := ℝ → ℝ → ℝ

def Along (p : Phase) (x y u v : ℝ) (t : ℝ) := p (x+t*u) (y+t*v)

abbrev Joint (p : Phase) := Continuous (Function.uncurry p)

def Directional (p : Phase) (L M : ℝ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) L, ∀ y ∈ Icc (0:ℝ) L,
    ∀ u v : ℝ, Jet (Along p x y u v) (M * (|u| + |v|)^5)

theorem scaled_samples {p : Phase} {L M r x y : ℝ} (hd : Directional p L M)
    (hm : 0 ≤ M) (hr : M*(2*r)^5 ≤ 1/2)
    (hx : x ∈ Icc (0:ℝ) L) (hy : y ∈ Icc (0:ℝ) L) (hh : 1 ≤ gap (p x y))
    {u v : ℝ} (hu : |u| ≤ r) (hv : |v| ≤ r) :
    1 ≤ 3844 * sample (Along p x y u v) := by
  refine force_samples (hd _ hx _ hy u v) ?_ (by simpa [Along] using hh)
  refine le_trans ?_ hr
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith) 5) hm

theorem lift_box {p : Phase} {L : ℝ} (hc : Joint p)
    (hz : ∀ y ∈ Icc (0:ℝ) L, p y y = 0)
    (h : ∀ x ∈ Icc (0:ℝ) L, ∀ y ∈ Icc (0:ℝ) L, gap (p x y) < 1)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) L) (hy : y ∈ Icc (0:ℝ) L) :
    |p x y| < π ∧ (2/π)*|p x y| ≤ gap (p x y) := by
  suffices hh : |p x y| < π from ⟨hh,gap_lower hh.le⟩
  by_contra! hh
  have hct : Continuous (fun t => |p t y|) :=
    (hc.comp (continuous_id.prodMk continuous_const)).abs
  have hm : π ∈ (fun t => |p t y|) '' Icc (0:ℝ) L :=
    isPreconnected_Icc.intermediate_value hy hx hct.continuousOn
      ⟨by simpa [hz _ hy] using Real.pi_pos.le,hh⟩
  obtain ⟨t,ht,he⟩ := hm
  change |p t y| = π at he
  have hlo := gap_lower (x := p t y) he.le
  rw [he,div_mul_cancel₀ _ Real.pi_pos.ne'] at hlo
  linarith [h t ht _ hy]

#print axioms difference_formula
#print axioms propagate
#print axioms force_samples
#print axioms scaled_samples
#print axioms lift_box
end Helmholtz.Simple.PhaseLift
end
