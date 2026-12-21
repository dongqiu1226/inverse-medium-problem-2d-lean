import P1S5Binomial
import Helmholtz.P1Generator

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
Convert the square array of derivatives into the exact total-degree
Taylor polynomial used in the stationary-value comparison.
-/
noncomputable section
namespace Helmholtz.P1S5Taylor
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair Polynomial
set_option maxHeartbeats 1600000

def normalized (B : GeneratorData) (i k : ℕ) :=
  ((k.factorial:ℂ)⁻¹) * (B k i / i.factorial)

def asPoly {J : ℕ} (m : Fin (J+1) → ℂ) :=
  ∑ i : Fin (J+1), C (m i) * X^i.val

variable {J : ℕ} {a : ℕ → ℂ} {A B : GeneratorData} {H P : ℂ[X]}
    {m : Fin (J+1) → ℂ} {p : ℂ}

theorem asPoly_coeff (m : Fin (J+1) → ℂ) (i : Fin (J+1)) :
    (asPoly m).coeff i.val = m i := by
  rw [asPoly,Polynomial.finsetSum_coeff,Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    have he : l.val ≠ i.val := fun he => hl (Fin.ext he)
    simp [coeff_C_mul_X_pow,he,Ne.symm he]
  simp

theorem asPoly_same (h : ∀ i : Fin (J+1), P.coeff i.val = m i) : Same J P (asPoly m) := by
  intro j hj
  let i : Fin (J+1) := ⟨j,by omega⟩
  exact (h i).trans (asPoly_coeff m i).symm

theorem flux_square (J : ℕ) (a : ℕ → ℂ) (B : GeneratorData) (P : ℂ[X]) :
    flux J a B P =
      ∑ i ∈ Finset.range (J+1), ∑ k ∈ Finset.range (J+1),
        C (normalized B i k) * correction J a ^ i * P^k := by
  unfold flux curve
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [normalized,map_mul]
  ring

theorem to_generator (a : ℕ → ℂ) (B : GeneratorData) (hp : Starts 1 P)
    (he : Same J P (asPoly m - C p)) :
    Same J (X * flux J a B P) (P1Flow.generator J (normalized B) p a m) := by
  have ht := flux_congr J a B he
  have hn : Starts 1 (asPoly m - C p) := Starts.one
    ((he 0 (Nat.zero_le _)).symm.trans (hp _ (by omega)))
  refine (Same.refl _).mul (ht.trans ?_)
  rw [flux_square]
  apply Same.sum
  intro i hi
  replace hi := Finset.mem_range.mp hi
  rw [show J+1-i=J-i+1 by omega]
  apply Same.trim _ (by omega)
  intro k hk _
  exact discard (Starts.one (correction_zero J a)) hn (by omega : J < i+k) _

theorem vector_generator {x : AngularJet}
    (hc : isCentered J a A B H) (hh : Starts 1 H)
    (hm : Same J (evaluate J a (velocity x) + H) (asPoly m - C p)) :
    Same J (evaluate J a (raise (values (vectorField A x))))
      (P1Flow.generator J (normalized B) p a m) := by
  have hp : Starts 1 (evaluate J a (velocity x)) := raise_start _ _ _
  have hq : Starts 1 (evaluate J a (velocity x)+H) := by
    apply Starts.one
    rw [coeff_add,hp 0 (by omega),hh 0 (by omega),add_zero]
  exact (velocity_eval _ _ _ _).trans (((Same.refl _).mul
    (translate_flux hc hh hp)).trans (to_generator a B hq hm))

#print axioms asPoly_coeff
#print axioms asPoly_same
#print axioms flux_square
#print axioms to_generator
#print axioms vector_generator
end Helmholtz.P1S5Taylor
end
