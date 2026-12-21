import InxDiagonal
import InxGain

/-!
TeX 2345–2364. Solve the reduced homological equation from the two
order-zero symbol operations. The residual is controlled in every
jet seminorm to every requested power, on one common parametrix.
-/
noncomputable section
open Finset

namespace Helmholtz.Instability.OffAxis
variable {S I : Type*} [AddCommGroup S] [Module ℝ S]
  {p : Jets S I} {J l : ℕ} {u : Family S} {c R : ℝ} {a : ℤ}

/-- A seminorm estimate at a fixed parameter value. In particular
the order r allowed on the right can depend on t. -/
def Tame (p : Jets S I) (J : ℕ) (T : Action S) : Prop :=
  ∀ t : ℕ, ∃ C : ℝ, ∃ r M : ℕ, 0 ≤ C ∧ ∀ N : ℕ, M ≤ N → 1 ≤ N →
  ∀ k : ℝ, Band J N k → ∀ v : Family S, ∀ b : ℝ, 0 ≤ b →
  (∀ i : I, p.tier i ≤ r → ∀ j : ℕ, j ≤ r → ‖p.value i j (v N k)‖ ≤ b) →
  ∀ i : I, p.tier i ≤ t → ∀ j : ℕ, j ≤ t → ‖p.value i j (T v N k)‖ ≤ C*b

theorem Tame.stable {T : Action S} (h : Tame p J T) : Stable p J T := by
  intro l s v hv t
  obtain ⟨C,r,M,hC,hM⟩ := h t
  obtain ⟨D,F,hD,hF⟩ := hv r
  refine ⟨C*D,max M F,mul_nonneg hC hD,?_⟩
  intro N hn hN k hk i hi j hj
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  rw [mul_assoc]
  exact hM N h₁ hN k hk v _ (mul_nonneg hD (cost_pos hN hk l s).le)
    (hF N h₂ hN k hk) i hi j hj

def correction (hp : Chart p c R) (hc : 0 < c) (a : ℤ) (T U : Action S)
    (u : Family S) : ℕ → Family S
  | 0 => quotient hp hc a u
  | n+1 => quotient hp hc a (-(rest T U (correction hp hc a T U u n)))

variable {T U : Action S}

theorem correction_grade (hp : Chart p c R) (hc : 0 < c) (ha : a ≠ 0) (hJ : 0 < J)
    (hT : Stable p J T) (hU : Stable p J U) (h : Grade p J l 0 u) (n : ℕ) :
    Grade p J l n (correction hp hc a T U u n) := by
  induction n with
  | zero => exact quotient_preserves hp hc ha hJ h
  | succ n ih =>
    rw [correction]
    exact quotient_preserves hp hc ha hJ (rest_gain hJ hT hU ih).neg

theorem telescopes (hp : Chart p c R) (hc : 0 < c) (a : ℤ) (T U : Action S)
    (u : Family S) (n : ℕ) :
    let f := correction hp hc a T U u
    u - (lead hp a + rest T U) («prefix» f n) = lead hp a (f n) := by
  dsimp only
  induction n with
  | zero => simp [correction,«prefix»,exact_division]
  | succ n ih =>
    have hh (f : ℕ → Family S) : «prefix» f (n+1) = «prefix» f n + f n := sum_range_succ _ _
    rw [hh,map_add,← sub_sub,ih,AddMonoidHom.add_apply]
    rw [show correction hp hc a T U u (n+1) = quotient hp hc a (-(rest T U (correction hp hc a T U u n))) from rfl,exact_division]
    abel

theorem solve_reduced (hp : Chart p c R) (hc : 0 < c) (hR : 0 ≤ R) (ha : a ≠ 0)
    (hJ : 0 < J) (hT : Stable p J T) (hU : Stable p J U) (h : Grade p J l 0 u) :
    ∃ B : Family S, Grade p J l 0 B ∧ Grade p J (l+1) 0 (restore B) ∧
      Negligible p J (u-(lead hp a + rest T U) B) := by
  let f := correction hp hc a T U u
  have hf : ∀ n : ℕ, Grade p J l n (f n) := correction_grade hp hc ha hJ hT hU h
  obtain ⟨B,hB⟩ := diagonal_sum hf
  have hb : Grade p J l 0 B := by simpa [«prefix»] using hB 0
  refine ⟨B,hb,restore_order hJ hb,grade_rapid (l := l) ?_⟩
  intro n
  have ht : u-(lead hp a + rest T U) B =
      lead hp a (f n) - (lead hp a (B-«prefix» f n) + rest T U (B-«prefix» f n)) := by
    have e : u - (lead hp a + rest T U) («prefix» f n) = lead hp a (f n) :=
      telescopes hp hc a T U u n
    rw [← e,← AddMonoidHom.add_apply,map_sub]
    abel
  rw [ht]
  exact (lead_preserves hp hc hR ha hJ (hf n)).sub
    ((lead_preserves hp hc hR ha hJ (hB n)).add
      ((rest_gain hJ hT hU (hB n)).weaken (Nat.le_succ _)))

#print axioms Tame.stable
#print axioms correction_grade
#print axioms telescopes
#print axioms solve_reduced

end Helmholtz.Instability.OffAxis
end
