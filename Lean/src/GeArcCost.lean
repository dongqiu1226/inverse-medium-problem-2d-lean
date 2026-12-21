import GeArcComplex

/-!
Lemma 5.6, lines 1843–1845. Classification C.
Keep the physical wave number k separate from L = |κ| = kρ.
All divisions used in the proof have positive denominators.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def reduced (L s k : ℝ) := width L ^ 2 * loss L s + 1/k
def budget (L s k : ℝ) := loss L s / L^2 + 1/(k*L)

variable {L M k s : ℝ}

theorem width_inv (hL : 0 < L) : width L ^ 2 = 1/L := by
  rw [eq_div_iff hL.ne',mul_comm,width_scale hL]

theorem budget_eq (hL : 0 < L) (s k : ℝ) :
    budget L s k = width L ^ 2 * reduced L s k := by
  unfold budget reduced
  rw [width_inv hL]
  ring

theorem reduced_bounds (hl : 1 ≤ L) (hs : 0 < s) (hk : 1 ≤ k) :
    0 < reduced L s k ∧ reduced L s k ≤ 3 ∧
    width L ^ 2 * loss L s ≤ reduced L s k ∧ 1/k ≤ reduced L s k ∧
    width L ^ 4 ≤ reduced L s k := by
  have hL := zero_lt_one.trans_le hl
  have hK := zero_lt_one.trans_le hk
  have hh := width_pos hL
  have hw := (powers_one hl).1.trans (powers_one hl).2
  obtain ⟨hd,_,_,ht⟩ := loss_bounds hl hs
  have hx := hh.trans_le hd
  have hw₁ : width L^2 ≤ width L := by rw [sq]; exact mul_le_of_le_one_left hh.le hw
  have hu := mul_le_of_le_one_left hx.le (hw₁.trans hw)
  have hk₁ : 1/k ≤ 1 := (div_le_iff₀ hK).mpr (by simpa using hk)
  have hr : 0 < 1/k := by positivity
  have ha : 0 < width L ^ 2 * loss L s := by positivity
  unfold reduced
  refine ⟨by positivity,by linarith,le_add_of_nonneg_right hr.le,
    le_add_of_nonneg_left ha.le,?_⟩
  rw [show width L^4 = width L^2*width L^2 by ring]
  exact (mul_le_mul_of_nonneg_left (hw₁.trans hd) (sq_nonneg _)).trans
    (le_add_of_nonneg_right hr.le)

theorem scaled_to_width (hL : 0 < L) {A D : ℝ}
    (hh : L^2*width L*A ≤ D) : A ≤ width L * (width L^2*D) := by
  have hd := width_pos hL
  apply le_of_mul_le_mul_left _ (by positivity : 0 < L^2*width L)
  exact hh.trans_eq (by
    calc
      _ = (L*width L^2)^2*D := by rw [width_scale hL]; ring
      _ = _ := by ring)

theorem nonstat_budget (hl : 1 ≤ L) (hs : 0 < s) (hk : 1 ≤ k) :
    1/L^2 + 1/(k*L) ≤ width L * reduced L s k := by
  have hL := zero_lt_one.trans_le hl
  have hK := zero_lt_one.trans_le hk
  have hd := width_pos hL
  have hw := (powers_one hl).1.trans (powers_one hl).2
  have ht := (loss_bounds hl hs).1
  have h₁ : 1/L^2 = width L * (width L^2 * width L) := by
    rw [show width L * (width L^2 * width L) = (width L^2)^2 by ring,width_inv hL]
    ring
  have h₂ : 1/(k*L) = (width L * width L) * (1/k) := by
    rw [← sq,width_inv hL]
    ring
  unfold reduced
  rw [mul_add,h₁,h₂]
  exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht (sq_nonneg _)) hd.le)
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd.le hw) (by positivity))

#print axioms width_inv
#print axioms budget_eq
#print axioms reduced_bounds
#print axioms scaled_to_width
#print axioms nonstat_budget
end Helmholtz.Simple.FiniteMorse.RealArc
end
