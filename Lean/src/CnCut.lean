import CircleModes

/-!
Lemma 2.2, source lines 429–441 and 482–490. Local operators are
viewed on the whole plane after source and observation cutoffs.
The angular L² norm uses dθ. Only the synthesis integral uses
dθ/(2π). This distinction accounts for the factor π below.
-/
noncomputable section
open MeasureTheory
open scoped Real
open Helmholtz.Radial.Circle
namespace Helmholtz.Direct.Cut

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Medium := Plane → ℝ
abbrev Space := Lp ℂ 2 (volume : Measure Plane)
abbrev Resolvent := Space →L[ℂ] Space
abbrev Synthesis := CircleL2 →L[ℂ] Space

def synthesisValue (u : Plane → ℝ → ℂ) (g : CircleL2) (x : Plane) :=
  (∫ θ, u x θ * g θ ∂ν) / ((2*π : ℝ) : ℂ)

def Represents (V : Synthesis) (u : Plane → ℝ → ℂ) : Prop :=
  ∀ g : CircleL2, ∀ᵐ x : Plane, V g x = synthesisValue u g x

/-- The diagonal of the jump identity with the same spatial cutoff
on both sides. Its application to the physical resolvent has to
be proved. The identity does not contain a norm bound on V. -/
def Jump (R : Resolvent) (V : Synthesis) : Prop :=
  ∀ w : Space, ∃ b : CircleL2,
    (∀ g : CircleL2, inner ℂ w (V g) = inner ℂ b g) ∧
    π*‖b‖^2 = 2*(inner ℂ w (R w)).im

def ResolventBound (A : Set Medium) (R : Medium → ℝ → Resolvent) (k₀ C : ℝ) :=
  ∀ m ∈ A, ∀ k : ℝ, k₀ ≤ k → ‖R m k‖ ≤ C/k

def SynthesisBound (A : Set Medium) (V : Medium → ℝ → Synthesis) (k₀ C : ℝ) :=
  ∀ m ∈ A, ∀ k : ℝ, k₀ ≤ k → ‖V m k‖ ≤ C / Real.sqrt k

theorem jump_pair {R : Resolvent} {V : Synthesis} (h : Jump R V)
    (w : Space) (g : CircleL2) :
    ‖inner ℂ w (V g)‖^2 ≤ (2/π)*‖R‖*‖w‖^2*‖g‖^2 := by
  obtain ⟨b,hb,he⟩ := h w
  have hm : (inner ℂ w (R w)).im ≤ ‖w‖*(‖R‖*‖w‖) :=
    (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (R.le_opNorm w) (norm_nonneg _))))
  have hu : ‖b‖^2 ≤ (2/π)*‖R‖*‖w‖^2 := by
    apply le_of_mul_le_mul_left _ Real.pi_pos
    rw [he]
    refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    have hp := Real.pi_pos
    field_simp
    <;> ring
  rw [hb]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)

theorem jump_bound {R : Resolvent} {V : Synthesis} (h : Jump R V) :
    ‖V‖ ≤ Real.sqrt ((2/π)*‖R‖) := by
  apply V.opNorm_le_bound (Real.sqrt_nonneg _)
  intro g
  by_cases hz : V g = 0
  · rw [hz,norm_zero]
    positivity
  have hp := norm_pos_iff.mpr hz
  have he := jump_pair h (V g) g
  have hself : ‖inner ℂ (V g) (V g)‖ = ‖V g‖^2 := by simp [inner_self_eq_norm_sq_to_K]
  rw [hself] at he
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  rw [← sq]
  exact he.trans_eq (by ring)

/-- The constant is fixed before choosing a medium and frequency.
This follows directly from the physical jump, with no extra angular
regularity and no summation over a frequency grid. -/
theorem transfer {A : Set Medium} {R : Medium → ℝ → Resolvent}
    {V : Medium → ℝ → Synthesis} {k₀ C : ℝ} (hk₀ : 0 < k₀)
    (hj : ∀ m ∈ A, ∀ k : ℝ, k₀ ≤ k → Jump (R m k) (V m k))
    (hR : ResolventBound A R k₀ C) :
    SynthesisBound A V k₀ (Real.sqrt ((2/π)*C)) := by
  intro m hm k hk
  have hp := hk₀.trans_le hk
  refine (jump_bound (hj m hm k hk)).trans ?_
  have hb := mul_le_mul_of_nonneg_left (hR m hm k hk) (by positivity : (0:ℝ) ≤ 2/π)
  refine (Real.sqrt_le_sqrt hb).trans_eq ?_
  have hC : 0 ≤ C := by
    have ht := (le_div_iff₀ hp).mp ((norm_nonneg _).trans (hR m hm k hk))
    simpa using ht
  rw [← mul_div_assoc,Real.sqrt_div (by positivity : 0 ≤ 2/π*C)]

#print axioms jump_pair
#print axioms jump_bound
#print axioms transfer

end Helmholtz.Direct.Cut
end
