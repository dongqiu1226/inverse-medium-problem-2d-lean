import P1S5VectorRows
import Helmholtz.P1S5Order

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
Translate the finite generator expansion from a moving base intercept
to a fixed one. Terms above the allowed total degree vanish before
the binomial regrouping.
-/
noncomputable section
namespace Helmholtz.P1S5Taylor
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair Polynomial
set_option maxHeartbeats 1650000

def center (J : ℕ) (a : ℕ → ℂ) (B : GeneratorData) (H : ℂ[X]) (k : ℕ) :=
  ∑ i ∈ Finset.range (J+1),
    C ((i.factorial:ℂ)⁻¹) * curve J a (B (k+i)) * H^i

def isCentered (J : ℕ) (a : ℕ → ℂ) (A B : GeneratorData) (H : ℂ[X]) :=
  ∀ k ≤ J, Same J (curve J a (A k)) (center J a B H k)

variable {J : ℕ} {a : ℕ → ℂ} {A B : GeneratorData} {P Q H : ℂ[X]}

theorem factorial_identity {n k : ℕ} (hk : k ≤ n) :
    C ((k.factorial:ℂ)⁻¹) * C (((n-k).factorial:ℂ)⁻¹) =
      C ((n.factorial:ℂ)⁻¹) * (n.choose k:ℂ[X]) := by
  rw [← map_natCast (Polynomial.C : ℂ →+* ℂ[X]),← map_mul,← map_mul]
  congr 1
  simpa only [mul_one,one_div,div_eq_mul_inv,mul_comm] using
    (choose_factorial hk 1 1).symm

theorem flux_congr (J : ℕ) (a : ℕ → ℂ) (B : GeneratorData) (he : Same J P Q) :
    Same J (flux J a B P) (flux J a B Q) :=
  Same.sum (fun k _ => (Same.refl _).mul (he.pow k))

theorem translate_flux (hc : isCentered J a A B H) (hh : Starts 1 H) (hp : Starts 1 P) :
    Same J (flux J a A P) (flux J a B (P+H)) := by
  let f := fun k i : ℕ => C ((k.factorial:ℂ)⁻¹) * C ((i.factorial:ℂ)⁻¹) *
    curve J a (B (k+i)) * H^i * P^k
  have ht : Same J (flux J a A P)
      (∑ k ∈ Finset.range (J+1), ∑ i ∈ Finset.range (J-k+1), f k i) := by
    apply Same.sum
    intro k hk
    replace hk := Finset.mem_range.mp hk
    refine (((Same.refl _).mul (hc k (by omega))).mul (Same.refl _)).trans ?_
    have he : C ((k.factorial:ℂ)⁻¹) * center J a B H k * P^k =
        ∑ i ∈ Finset.range (J+1), f k i := by
      rw [center,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      unfold f
      ring
    rw [he]
    apply Same.trim (f k) (by omega)
    intro i hi _
    exact discard hh hp (by omega : J < i+k) _
  rw [triangle] at ht
  refine ht.trans (Same.sum ?_)
  intro n _
  rw [add_pow,Finset.mul_sum]
  refine Same.sum fun k hk => ?_
  replace hk := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  unfold f
  rw [Nat.add_sub_of_le hk,factorial_identity hk]
  have he (u v w r s : ℂ[X]) : u*v*w*r*s=u*w*(s*r*v) := by ring
  rw [he]

#print axioms factorial_identity
#print axioms flux_congr
#print axioms translate_flux
end Helmholtz.P1S5Taylor
end
