import AngularGradient
import AngularLeibniz

/- The real annular mode used for Lemma 5.8. The high order term in
Leibniz's formula is multiplied by turn(x), whose norm is at most one.
Every other term gains one power in the induction on the mode index. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Angular

def jetBound (j : ℕ) (A : ℝ) : Prop :=
  ∀ i : ℕ, i ≤ j → ∀ N : ℕ, ∀ x ∈ carrierDisk,
    ‖iteratedFDeriv ℝ i (pureMode N) x‖ ≤ A * (N+1:ℝ)^i

theorem disk_jets {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (r : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i : ℕ, i ≤ r → ∀ z ∈ carrierDisk,
      ‖iteratedFDeriv ℝ i f z‖ ≤ B := by
  have hh (i : ℕ) : ∃ b : ℝ, ∀ z ∈ carrierDisk, ‖iteratedFDeriv ℝ i f z‖ ≤ b := by
    obtain ⟨b,hb⟩ := (isCompact_closedBall (0:Plane) (1/4)).exists_bound_of_continuousOn
      ((smooth_order hf i).continuous_iteratedFDeriv').continuousOn
    exact ⟨b,hb⟩
  choose b hb using hh
  induction r with
  | zero =>
    refine ⟨max 1 (b 0),le_max_left _ _,?_⟩
    intro i hi z hz
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact (hb 0 z hz).trans (le_max_right _ _)
  | succ r hr =>
    obtain ⟨B,hB,h⟩ := hr
    refine ⟨max B (b (r+1)),hB.trans (le_max_left _ _),?_⟩
    intro i hi z hz
    rcases Nat.eq_or_lt_of_le hi with h'|h'
    · subst i
      exact (hb (r+1) z hz).trans (le_max_right _ _)
    · exact (h i (by omega) z hz).trans (le_max_left _ _)

theorem zero_jets : jetBound 0 1 := by
  intro i hi N z _
  obtain rfl := Nat.eq_zero_of_le_zero hi
  rw [norm_iteratedFDeriv_zero,pure_norm,pow_zero,mul_one]
  have he : mode 0 z = radial z := by simp [mode,pureMode]
  rw [← he]
  exact (le_abs_self _).trans (mode_bound 0 z)

def increment (r : ℕ) (A B : ℝ) :=
  ((2:ℝ)^(r+1)-1)*A*B

theorem jet_increment {r : ℕ} {A B : ℝ} (ha : 1 ≤ A) (hb : 1 ≤ B)
    (h : jetBound r A)
    (ht : ∀ i : ℕ, i ≤ r+1 → ∀ z ∈ carrierDisk,
      ‖iteratedFDeriv ℝ i turn z‖ ≤ B)
    (N : ℕ) {z : Plane} (hz : z ∈ carrierDisk) :
    ‖iteratedFDeriv ℝ (r+1) (pureMode (N+1)) z‖ ≤
      ‖iteratedFDeriv ℝ (r+1) (pureMode N) z‖ + increment r A B*(N+1:ℝ)^r := by
  have ha' : 0 < A := zero_lt_one.trans_le ha
  have hv : 1 ≤ (N+1:ℝ) := by simp
  have hb' : 0 < B := zero_lt_one.trans_le hb
  rw [pure_succ]
  have hs (i : ℕ) (hi : i < r+1) :
      ‖iteratedFDeriv ℝ i (pureMode N) z‖ ≤ A * (N+1:ℝ)^r := by
    have hir := Nat.lt_succ_iff.mp hi
    exact (h i hir N z hz).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv hir) ha'.le)
  apply (derivative_product (r+1) z (pure_smooth N) turn_smooth
    (by positivity : 0 ≤ A*(N+1:ℝ)^r) hb'.le hs (fun i hi => ht i hi z hz)).trans
  apply add_le_add (mul_le_of_le_one_right (norm_nonneg _) (turn_bound z))
  unfold increment
  exact le_of_eq (by ring)

theorem power_gain {r : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    x^(r+1)+x^r ≤ (x+1)^(r+1) := by
  rw [pow_succ,pow_succ]
  have hv := pow_le_pow_left₀ hx (le_add_of_nonneg_right zero_le_one : x ≤ x+1) r
  nlinarith [mul_le_mul_of_nonneg_right hv hx]

theorem all_jets (r : ℕ) : ∃ A : ℝ, 1 ≤ A ∧ jetBound r A := by
  induction r with
  | zero => exact ⟨1,le_rfl,zero_jets⟩
  | succ r hr =>
    obtain ⟨A,ha,h⟩ := hr
    obtain ⟨B,hb,ht⟩ := disk_jets turn_smooth (r+1)
    obtain ⟨D,_,hD⟩ := disk_jets (pure_smooth 0) (r+1)
    let L := max (max A D) (increment r A B)
    have hA : A ≤ L := (le_max_left _ _).trans (le_max_left _ _)
    have hL : 0 < L := zero_lt_one.trans_le (ha.trans hA)
    refine ⟨L,ha.trans hA,?_⟩
    intro i hi N z hz
    rcases Nat.eq_or_lt_of_le hi with h'|h'
    · subst i
      induction N with
      | zero =>
        simpa only [Nat.cast_zero,zero_add,one_pow,mul_one] using
          (hD _ le_rfl z hz).trans
            (show D ≤ L from (le_max_right _ _).trans (le_max_left _ _))
      | succ N ih =>
        apply (jet_increment ha hb h ht N hz).trans
        apply (add_le_add ih (mul_le_mul_of_nonneg_right
          (show increment r A B ≤ L from le_max_right _ _) (by positivity))).trans
        rw [← mul_add,Nat.cast_succ]
        exact mul_le_mul_of_nonneg_left (power_gain (by positivity)) hL.le
    · exact (h i (by omega) N z hz).trans (mul_le_mul_of_nonneg_right hA (by positivity))

#print axioms disk_jets
#print axioms zero_jets
#print axioms jet_increment
#print axioms power_gain
#print axioms all_jets
end Helmholtz.Concentration.Angular
end
