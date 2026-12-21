import Helmholtz.P1Intertwine

/-! Section 6, lines 2377–2388, C. Construction of the even outgoing
series, and passage from the source equation to the original resolvent. -/
noncomputable section
open Finset
namespace Helmholtz.Instability.P1Off

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (P : X →ₗ[ℝ] X) (G Q : X →L[ℝ] X) (B L : ℕ → X →ₗ[ℝ] X)
  (u : X) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (C : X →L[ℝ] Y)

def series : ℕ → X
  | 0 => u
  | n+1 => G (∑ i ∈ range (n+1), L i (series (n-i)))
termination_by n => n
decreasing_by omega

def source (n : ℕ) := ∑ i ∈ range (n+1), L i (series G L u (n-i))

theorem series_zero : series G L u 0 = u := by rw [series]

theorem series_step (n : ℕ) : series G L u (n+1) = G (source G L u n) := by rw [series,source]

theorem series_even (hl : ∀ i, i%2=0 → ∀ x, L i x = 0) (n : ℕ) (hn : n%2=1) :
    series G L u n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [series]
      suffices (∑ i ∈ range (n+1), L i (series G L u (n-i))) = 0 by rw [this,map_zero]
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      by_cases h : i%2=0
      · exact hl i h _
      rw [ih (n-i) (by omega) (by omega),map_zero]

theorem outgoing (h₀ : ∀ x, B 0 x = x) (n : ℕ)
    (hG : P (G (source G L u n)) = source G L u n)
    (hc : ∀ i ≤ n, ∀ x, G (P (B (i+1) x)) = B (i+1) x) :
    G (P (field B (series G L u) (n+1))) = field B (series G L u) (n+1) := by
  unfold field
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  cases i with
  | zero => rw [h₀,Nat.sub_zero,series_step,hG]
  | succ i => exact hc i (by omega) _

theorem compact_test (h₀ : ∀ x, B 0 x = x) (hl : ∀ i, i%2=0 → ∀ x, L i x = 0)
    (n : ℕ) (hn : (n+1)%2=1)
    (hc : ∀ i ≤ n, ∀ x, C (P (B (i+1) x)) = 0) :
    C (P (field B (series G L u) (n+1))) = 0 := by
  unfold field
  rw [map_sum,map_sum]
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  cases i with
  | zero => rw [h₀,Nat.sub_zero,series_even G L u hl _ hn,map_zero,map_zero]
  | succ i => exact hc i (by omega) _

theorem recurrence (h₀ : ∀ x, B 0 x = x) (n : ℕ)
    (hG : ∀ j ≤ n, P (G (source G L u j)) = source G L u j)
    {η ε : ℝ} (hcut : ‖B (n+1) (P u)‖ ≤ η)
    (he : ∀ i ≤ n, ‖defect P Q B L i (series G L u (n-i))‖ ≤ ε) :
    ‖P (field B (series G L u) (n+1)) - Q (field B (series G L u) n)‖ ≤
      ((n:ℝ)+1)*ε + η := by
  refine error_bound P Q B L (series G L u) n h₀ ?_ ?_ he
  · intro j hj
    rw [series_step,hG j hj,source]
  rwa [series_zero]

#print axioms series_zero
#print axioms series_step
#print axioms series_even
#print axioms outgoing
#print axioms compact_test
#print axioms recurrence
end Helmholtz.Instability.P1Off
