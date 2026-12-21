import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 6, lines 2513–2555, C. Uniformization of homogeneous estimates.
An ordinary semiclassical theorem for bounded sequences suffices to prove a
polynomial loss in N. The degree of the polynomial bound for each fixed
symbol derivative may increase arbitrarily fast with the derivative order. -/
noncomputable section
open Filter
namespace Helmholtz.Instability.P1Uniform

def Polynomial {ι : Type*} (N f : ι → ℝ) :=
  ∃ A C : ℝ, 0 < C ∧ ∃ L : ℕ, ∀ x, A ≤ N x → f x ≤ C*N x^L

def Bounded (f : ℕ → ℝ) := ∃ C : ℝ, ∀ i, f i ≤ C

theorem bounded_of_eventually {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in atTop, f i ≤ C) :
    Bounded f := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 h
  obtain ⟨M,hM⟩ := ((Finset.range n).finite_toSet.image f).bddAbove
  refine ⟨max C M,fun i => ?_⟩
  rcases le_or_gt n i with h|h
  · exact (hn i h).trans (le_max_left _ _)
  exact (hM (show f i ∈ f '' (Finset.range n : Set ℕ) from
    ⟨i,Finset.mem_range.mpr h,rfl⟩)).trans (le_max_right _ _)

variable {ι : Type*} {N f : ι → ℝ}

theorem Polynomial.rescale (hf : Polynomial N f) (x : ℕ → ι)
    (hx : ∀ i : ℕ, (i:ℝ)+1 ≤ N (x i)) :
    Bounded (fun i => (N (x i)^i)⁻¹ * f (x i)) := by
  obtain ⟨A,C,hC,L,h⟩ := hf
  obtain ⟨n,hn⟩ := exists_nat_gt A
  apply bounded_of_eventually (C:=C)
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop n] with i hi hin
  have hv : (n:ℝ) ≤ i := by exact_mod_cast hin
  have hp : 1 ≤ N (x i) := by linarith [hx i,Nat.cast_nonneg (α:=ℝ) i]
  have hu := (h (x i) (by linarith [hx i])).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp hi) hC.le)
  rw [inv_mul_le_iff₀ (pow_pos (by linarith : 0 < N (x i)) i),mul_comm]
  exact hu

theorem diagonal (N f : ι → ℝ) (d : ℕ)
    (h : ∀ x : ℕ → ι, (∀ i : ℕ, (i:ℝ)+1 ≤ N (x i)) →
      ∃ C : ℝ, ∀ᶠ i in atTop, ((N (x i)^i)⁻¹)^d * f (x i) ≤ C) :
    Polynomial N f := by
  by_contra hbad
  unfold Polynomial at hbad
  push Not at hbad
  have hb (i : ℕ) : ∃ x, (i:ℝ)+1 ≤ N x ∧ ((i:ℝ)+1) * N x^(i*d) < f x :=
    hbad (i+1) (i+1) (by positivity) (i*d)
  choose x hx hh using hb
  obtain ⟨C,hC⟩ := h x hx
  obtain ⟨n,hn⟩ := exists_nat_gt C
  obtain ⟨i,hi,hb⟩ := (hC.and (eventually_ge_atTop n)).exists
  have hv : (n:ℝ) ≤ i := by exact_mod_cast hb
  have hp : 0 < N (x i) := by linarith [hx i,Nat.cast_nonneg (α:=ℝ) i]
  rw [inv_pow,← pow_mul,inv_mul_le_iff₀ (pow_pos hp _),mul_comm] at hi
  exact (not_lt_of_ge hi) (lt_trans
    (mul_lt_mul_of_pos_right (by linarith : C < (i:ℝ)+1) (pow_pos hp _)) (hh i))

#print axioms bounded_of_eventually
#print axioms Polynomial.rescale
#print axioms diagonal
end Helmholtz.Instability.P1Uniform
