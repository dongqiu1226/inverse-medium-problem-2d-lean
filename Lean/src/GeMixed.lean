import GeTower

/-!
Appendix B.2, lines 2952–2965. Classification C.
The real parameter supplies one degree per power of X. Only angular
coefficients with i+n ≤ J enter the substitution of a complex root.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

abbrev Table := ℕ → ℕ → ℂ

def convol (a b : Table) (i n : ℕ) :=
  ∑ j ∈ Finset.range (i+1), ∑ k ∈ Finset.range (n+1), a j k * b (i-j) (n-k)

theorem mixed_congr {J : ℕ} (p : P) {a b : Table}
    (h : ∀ i n, i+n ≤ J → a i n = b i n) : mixed J p a = mixed J p b := by
  unfold mixed tower
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi' := Finset.mem_range.mp hi
  dsimp only
  rw [scalar_congr (J := J-i) p (a := a i) (b := b i) (fun n hn => h i n (by omega))]

theorem mixed_equal {J : ℕ} {p q : P} (h : Match J p q) (a : Table) :
    Match J (mixed J p a) (mixed J q a) := by
  unfold mixed tower
  refine match_sum _ _ _ ?_
  intro i _
  refine (Match.refl J _).mul ?_
  unfold scalar tower
  refine match_sum _ _ _ ?_
  intro n _
  exact (h.pow n).mul (Match.refl _ _)

theorem mixed_add (J : ℕ) (p : P) (a b : Table) :
    mixed J p (fun i n => a i n + b i n) = mixed J p a + mixed J p b := by
  unfold mixed tower
  simp only [scalar_add,mul_add,Finset.sum_add_distrib]

theorem mixed_sub (J : ℕ) (p : P) (a b : Table) :
    mixed J p (fun i n => a i n - b i n) = mixed J p a - mixed J p b := by
  unfold mixed tower
  simp only [scalar_sub,mul_sub,Finset.sum_sub_distrib]

theorem mixed_sum {ι : Type*} (J : ℕ) (p : P) (s : Finset ι) (a : ι → Table) :
    mixed J p (fun i n => ∑ l ∈ s, a l i n) = ∑ l ∈ s, mixed J p (a l) := by
  unfold mixed tower
  simp only [scalar_sum,Finset.mul_sum]
  exact Finset.sum_comm

theorem mixed_const (J : ℕ) (p : P) (a : ℕ → ℂ) :
    mixed J p (fun i n => if n = 0 then a i else 0) = package J a := by
  unfold mixed tower
  simp only [scalar_const]
  exact scalar_X J a

theorem mixed_zero (J : ℕ) (p : P) : mixed J p (fun _ _ => 0) = 0 := by
  simp [mixed,tower,scalar_zero]

theorem mixed_mul {J : ℕ} {p : P} (hp : Vanish 1 p) (a b : Table) :
    Match J (mixed J p (convol a b)) (mixed J p a * mixed J p b) := by
  unfold mixed
  refine tower_mul X_vanish ?_
  intro i hi
  change Match (J-i) (scalar (J-i) p (fun n =>
      ∑ j ∈ Finset.range (i+1), ∑ k ∈ Finset.range (n+1), a j k * b (i-j) (n-k))) _
  rw [scalar_sum (J-i) p (Finset.range (i+1))
    (fun j n => ∑ k ∈ Finset.range (n+1), a j k * b (i-j) (n-k))]
  refine match_sum _ _ _ ?_
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have h : Match (J-i) (scalar (J-i) p (fun n =>
      ∑ k ∈ Finset.range (n+1), a j k * b (i-j) (n-k)))
      (scalar (J-i) p (a j) * scalar (J-i) p (b (i-j))) :=
    scalar_mul hp (fun _ _ => rfl)
  exact h.trans ((scalar_lower hp (a j) (show J-i ≤ J-j by omega)).symm.mul
    (scalar_lower hp (b (i-j)) (show J-i ≤ J-(i-j) by omega)).symm)

theorem outer_coeff {J j : ℕ} (a : ℕ → P) (hj : j ≤ J) :
    (tower J X a).coeff j = ∑ i ∈ Finset.range (j+1), (a i).coeff (j-i) := by
  unfold tower
  rw [coeff_sum_fin]
  have he : (∑ i ∈ Finset.range (J+1), (X^i*a i).coeff j) =
      ∑ i ∈ Finset.range (j+1), (X^i*a i).coeff j := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro i _ hi
    simp only [Finset.mem_range] at hi
    exact coeff_x_large _ (by omega)
  rw [he]
  refine Finset.sum_congr rfl ?_
  intro i hi
  exact coeff_x_left _ (by simpa using hi)

theorem mixed_coeff {J j : ℕ} {p : P} (hp : Vanish 1 p) (a : Table) (hj : j ≤ J) :
    (mixed J p a).coeff j =
      ∑ i ∈ Finset.range (j+1), ∑ n ∈ Finset.range (j-i+1), (p^n).coeff (j-i) * a i n := by
  rw [mixed,outer_coeff _ hj]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact coeff_scalar hp _ (Nat.sub_le_sub_right hj _)

theorem mixed_base (J : ℕ) {p : P} (hp : Vanish 1 p) (a : Table) :
    (mixed J p a).coeff 0 = a 0 0 := by
  rw [mixed_coeff hp a (Nat.zero_le J)]
  simp

theorem correction_zero (J : ℕ) (a : ℕ → ℂ) : Vanish 1 (correction J a) := by
  intro i hi
  have he : i = 0 := by omega
  rw [he,correction,coeff_sum_fin]
  exact Finset.sum_eq_zero (fun i _ => by simp [coeff_C_mul])

theorem correction_match (J : ℕ) {p : P} (hp : Vanish 1 p) :
    Match J (correction J (fun n => p.coeff n)) p := by
  have h₀ : p.coeff 0 = 0 := hp 0 zero_lt_one
  have he : correction J (fun n => p.coeff n) = package J (fun n => p.coeff n) := by
    unfold package correction
    rw [Finset.sum_range_succ']
    simp [h₀]
  intro j hj
  rw [he,coeff_package J _ hj]

def endpointTable (Φ : PhaseJet) (z z' : Plane) (θ : ℝ) (d : ℕ) : Table :=
  fun i n => iteratedDeriv (n+d) (fun s => Φ i z' s - Φ i z s) θ / (n.factorial : ℂ)

theorem substituted_eq (Φ : PhaseJet) (J : ℕ) (z z' : Plane) (θ : ℝ)
    (a : ℕ → ℂ) (d : ℕ) {j : ℕ} (hj : j ≤ J) :
    substituted Φ J z z' θ a d j =
      (mixed J (correction J a) (endpointTable Φ z z' θ d)).coeff j := by
  rw [mixed_coeff (correction_zero J a) _ hj]
  unfold substituted endpointTable
  simp only [mul_div_assoc]

#print axioms mixed_congr
#print axioms mixed_equal
#print axioms mixed_add
#print axioms mixed_sub
#print axioms mixed_sum
#print axioms mixed_const
#print axioms mixed_zero
#print axioms mixed_mul
#print axioms outer_coeff
#print axioms mixed_coeff
#print axioms mixed_base
#print axioms correction_zero
#print axioms correction_match
#print axioms substituted_eq
end Helmholtz.Concentration.BTwo.Ge
end
