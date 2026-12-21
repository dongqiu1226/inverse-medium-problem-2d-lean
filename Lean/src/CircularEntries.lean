import CircularPairing

/-!
Lemma 5.1, high and low modes of the same point-source kernel. The sets
of Fourier indices are arbitrary and finite; the constants will not
depend on their cardinality. High modes are controlled by the source
vectors before applying the response, never by an assumed near-field
estimate for the unknown medium.
-/
noncomputable section
namespace Helmholtz.Simple.CircularData
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real
open Helmholtz.Simple.PhaseLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def entrySq (F : Signal) (i j : ℤ) := ‖fourierEntry F (-i) j‖^2
def block (I : Finset ℤ) (F : Signal) := ∑ i ∈ I, ∑ j ∈ I, entrySq F i j

def sourceEnergy (a : ℤ → E) (j : ℤ) := ‖a j‖^2
def high (N : ℕ) (a : ℤ → E) (j : ℤ) :=
  if j.natAbs ≤ N then 0 else sourceEnergy a j

def responseBound (B : Response E) := (‖periodC‖ * ‖B‖)^2
def lowBound (C : ℝ) := π*C^2/32

theorem entry_nonneg (F : Signal) (i j : ℤ) : 0 ≤ entrySq F i j := sq_nonneg _

theorem high_nonneg (N : ℕ) (a : ℤ → E) (i : ℤ) : 0 ≤ high N a i := by
  unfold high sourceEnergy
  split <;> positivity

theorem point_size (B : Response E) {p : ℝ → E} {a : ℤ → E}
    (hp : Expansion p a) (i j : ℤ) :
    entrySq (measurement B p p 1) i j ≤
      responseBound B * (sourceEnergy a i * sourceEnergy a j) := by
  rw [entrySq,entry_modes B hp hp,mul_one,neg_neg,norm_mul]
  have h₁ := ((B (a i)).le_opNorm (a j)).trans
    (mul_le_mul_of_nonneg_right (B.le_opNorm (a i)) (norm_nonneg _))
  have h₂ := mul_le_mul_of_nonneg_left h₁ (norm_nonneg periodC)
  refine (pow_le_pow_left₀ (by positivity) h₂ 2).trans_eq ?_
  unfold responseBound sourceEnergy
  ring

theorem low_size (B : Response E) {V : ℤ → E} {H : ℤ → ℂ} {p g f : ℝ → E}
    (hp : Expansion p (pointMode H V))
    (hg : Expansion g (planeMode (-Complex.I) V))
    (hf : Expansion f (planeMode Complex.I V))
    {k C : ℝ} (hk : 0 < k) {i j : ℤ}
    (hi : k*‖H i‖^2 ≤ C) (hj : k*‖H j‖^2 ≤ C) :
    k * entrySq (measurement B p p 1) i j ≤
      lowBound C * entrySq (measurement B g f (farPrefactor k)) i j := by
  rw [entrySq,point_far_identity B hp hg hf hk,neg_neg]
  have hc := (show 0 ≤ k*‖H i‖^2 by positivity).trans hi
  have h := mul_le_mul hi hj (by positivity) hc
  calc
    _ = π/32 * ((k*‖H i‖^2)*(k*‖H j‖^2)) *
        entrySq (measurement B g f (farPrefactor k)) i j := by unfold entrySq; ring
    _ ≤ π/32 * (C*C) * entrySq (measurement B g f (farPrefactor k)) i j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity))
        (entry_nonneg _ _ _)
    _ = _ := by unfold lowBound; ring

theorem mixed_entry (B : Response E) {V : ℤ → E} {H : ℤ → ℂ} {p g f : ℝ → E}
    (hp : Expansion p (pointMode H V))
    (hg : Expansion g (planeMode (-Complex.I) V))
    (hf : Expansion f (planeMode Complex.I V))
    {k C : ℝ} (hk : 0 < k) {N : ℕ} (hL : ∀ i : ℤ, i.natAbs ≤ N → k*‖H i‖^2 ≤ C)
    (i j : ℤ) :
    let a := pointMode H V
    k * entrySq (measurement B p p 1) i j ≤
      lowBound C * entrySq (measurement B g f (farPrefactor k)) i j +
      k * responseBound B * (high N a i * sourceEnergy a j +
        sourceEnergy a i * high N a j) := by
  let a := pointMode H V
  have h₁ : 0 ≤ high N a i * sourceEnergy a j :=
    mul_nonneg (high_nonneg _ _ _) (sq_nonneg _)
  have h₂ : 0 ≤ sourceEnergy a i * high N a j :=
    mul_nonneg (sq_nonneg _) (high_nonneg _ _ _)
  have h₃ : 0 ≤ lowBound C * entrySq (measurement B g f (farPrefactor k)) i j :=
    mul_nonneg (by unfold lowBound; positivity) (entry_nonneg _ _ _)
  have h₄ : 0 ≤ k * responseBound B := by unfold responseBound; positivity
  by_cases h : i.natAbs ≤ N ∧ j.natAbs ≤ N
  · exact (low_size B hp hg hf hk (hL _ h.1) (hL _ h.2)).trans
      (le_add_of_nonneg_right (mul_nonneg h₄ (add_nonneg h₁ h₂)))
  have h' : sourceEnergy a i * sourceEnergy a j ≤
      high N a i * sourceEnergy a j + sourceEnergy a i * high N a j := by
    by_cases hi : i.natAbs ≤ N
    · have hj : ¬ j.natAbs ≤ N := fun hj => h ⟨hi,hj⟩
      rw [show high N a j = sourceEnergy a j by simp [high,hj]]
      exact le_add_of_nonneg_left h₁
    · rw [show high N a i = sourceEnergy a i by simp [high,hi]]
      exact le_add_of_nonneg_right h₂
  have hb := mul_le_mul_of_nonneg_left (point_size B hp i j) hk.le
  rw [← mul_assoc] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left h' h₄).trans (le_add_of_nonneg_left h₃))

#print axioms entry_nonneg
#print axioms high_nonneg
#print axioms point_size
#print axioms low_size
#print axioms mixed_entry
end Helmholtz.Simple.CircularData
end
