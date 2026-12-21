import Mathlib

/-!
Class C. Lemma 5.9, source/main.tex 3092–3104.
The index n starts at zero and represents the coefficient of λ^(n+1).
The estimates close on the triangular set n+r ≤ D. All constants below
are finite sums independent of the scale and angular evaluation point.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Real Finset
set_option maxHeartbeats 1300000

def weight (α : ℝ) (n r : ℕ) := ((n:ℝ)+1)*α+2-r
def pweight (α : ℝ) (k n r : ℕ) := (n:ℝ)*α+k-r
def gweight (α : ℝ) (k r : ℕ) := α+5/2-(k:ℝ)-r

def powerCost (B : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | k+1, n, r =>
      ∑ j ∈ range n, ∑ l ∈ range (r+1),
        (r.choose l : ℝ) * B * powerCost B k (n-(j+1)) (r-l)

def fieldCost (A B : ℝ) (n r : ℕ) :=
  ∑ k ∈ range (n+1), ∑ l ∈ range (r+1),
    ((r.choose l : ℝ) * A / k.factorial) * powerCost B k n (r-l)

def cap (D : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ n ∈ range (D+1), ∑ r ∈ range (D+1), |f n r|

variable {h α τ B C A : ℝ} {D n r j k l : ℕ}

theorem cap_nonneg (D : ℕ) (f : ℕ → ℕ → ℝ) : 0 ≤ cap D f := by
  unfold cap
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))

theorem le_cap (hn : n ≤ D) (hr : r ≤ D) (f : ℕ → ℕ → ℝ) : f n r ≤ cap D f := by
  have ha : |f n r| ≤ ∑ t ∈ range (D+1), |f n t| :=
    single_le_sum (f := fun t => |f n t|) (fun _ _ => abs_nonneg _) (mem_range.mpr (show r < D+1 by omega))
  exact ((le_abs_self _).trans ha).trans
    (single_le_sum (f := fun t => ∑ u ∈ range (D+1), |f t u|) (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
      (mem_range.mpr (show n < D+1 by omega)))

theorem weight_shift (hj : j < n) (hl : l ≤ r) (α : ℝ) (k : ℕ) :
    weight α j (l+1) + pweight α k (n-(j+1)) (r-l) = pweight α (k+1) n r := by
  unfold weight pweight
  rw [Nat.cast_sub hj,Nat.cast_sub hl]
  push_cast
  ring

theorem generator_shift (hl : l ≤ r) (α : ℝ) (k n : ℕ) :
    gweight α k l + pweight α k n (r-l) = weight α n r+1/2 := by
  unfold gweight pweight weight
  rw [Nat.cast_sub hl]
  ring

theorem power_step (hh : 0 < h) (hj : j < n) (hl : l ≤ r) (hB : 0 ≤ B)
    {x y : ℂ} (hx : ‖x‖ ≤ B*h^weight α j (l+1))
    (hy : ‖y‖ ≤ C*h^pweight α k (n-(j+1)) (r-l)) :
    ‖(r.choose l : ℂ)*x*y‖ ≤
      (r.choose l : ℝ)*B*C*h^pweight α (k+1) n r := by
  simp only [norm_mul,Complex.norm_natCast]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hx (by positivity)) hy (by positivity)
    (by positivity)).trans_eq ?_
  rw [← weight_shift hj hl,Real.rpow_add hh]
  ring

theorem field_step (hh : 0 < h) (hl : l ≤ r) (hA : 0 ≤ A) (hτ : 0 ≤ τ)
    {a y : ℂ} (ha : ‖a‖ ≤ A*h^gweight α k l*τ)
    (hy : ‖y‖ ≤ C*h^pweight α k n (r-l)) :
    ‖(r.choose l : ℂ)*a/k.factorial*y‖ ≤
      (r.choose l : ℝ)*A/k.factorial*C*h^(weight α n r+1/2)*τ := by
  simp only [norm_mul,norm_div,Complex.norm_natCast]
  refine (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha
    (by positivity)) (by positivity)) hy (by positivity) (by positivity)).trans_eq ?_
  rw [← generator_shift hl α k n,Real.rpow_add hh]
  ring

theorem absorb (hh : h ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Icc 0 1) (hC : 0 ≤ C) (p : ℝ) :
    C*h^(p+1/2)*τ ≤ C*h^p := by
  have hp := hh.1
  have he : h^(p+1/2) ≤ h^p := Real.rpow_le_rpow_of_exponent_ge hp hh.2 (by linarith)
  exact (mul_le_of_le_one_right (by positivity) hτ.2).trans
    (mul_le_mul_of_nonneg_left he hC)

#print axioms cap_nonneg
#print axioms le_cap
#print axioms weight_shift
#print axioms generator_shift
#print axioms power_step
#print axioms field_step
#print axioms absorb
end Helmholtz.P1S5Flow
end
