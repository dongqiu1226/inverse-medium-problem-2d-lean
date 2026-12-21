import GeCoefficient

/-!
Appendix B.2, lines 2947–2965. Classification C.
Triangular truncation in a real parameter and a complex angle increment.
Terms of total degree above J are never needed.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def tower (J : ℕ) (p : P) (a : ℕ → P) : P :=
  ∑ i ∈ Finset.range (J+1), p^i * a i

def scalar (J : ℕ) (p : P) (a : ℕ → ℂ) : P := tower J p (fun i => C (a i))

def mixed (J : ℕ) (p : P) (a : ℕ → ℕ → ℂ) : P :=
  tower J X (fun i => scalar (J-i) p (a i))

theorem triangular {E : Type*} [AddCommMonoid E] (J : ℕ) (f : ℕ → ℕ → E) :
    (∑ i ∈ Finset.range (J+1), ∑ j ∈ Finset.range (i+1), f j (i-j)) =
      ∑ i ∈ Finset.range (J+1), ∑ j ∈ Finset.range (J-i+1), f i j := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ _ (J+1),ih,
      Finset.sum_range_succ (fun j => f j (J+1-j)) (J+1),
      Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range (J+1-i+1), f i j) (J+1)]
    simp only [Nat.sub_self,zero_add,Finset.sum_range_one]
    rw [← add_assoc,← Finset.sum_add_distrib]
    refine congrArg (fun x => x + f (J+1) 0) (Finset.sum_congr rfl ?_)
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [show J+1-i = J-i+1 by omega,Finset.sum_range_succ _ (J-i+1)]

theorem match_tail {J m n : ℕ} {A : ℕ → P} (hm : m ≤ n)
    (h : ∀ i, m < i → i ≤ n → Vanish (J+1) (A i)) :
    Match J (∑ i ∈ Finset.range (n+1), A i) (∑ i ∈ Finset.range (m+1), A i) := by
  intro j hj
  rw [coeff_sum_fin,coeff_sum_fin]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro i hi hi'
  simp only [Finset.mem_range] at hi hi'
  exact h i (by omega) (by omega) j (by omega)

theorem match_of_weight {J i : ℕ} {p a b : P} (hp : Vanish 1 p)
    (h : Match (J-i) a b) : Match J (p^i*a) (p^i*b) := by
  rw [vanishes_iff,← mul_sub]
  exact ((hp.power i).mul (vanishes_iff.mp h)).lower (by omega)

theorem tower_match {J : ℕ} {p : P} {a b : ℕ → P} (hp : Vanish 1 p)
    (h : ∀ i ≤ J, Match (J-i) (a i) (b i)) :
    Match J (tower J p a) (tower J p b) := by
  unfold tower
  refine match_sum _ _ _ ?_
  intro i hi
  exact match_of_weight hp (h i (by simpa using hi))

theorem tower_mul_exact (J : ℕ) {p : P} (hp : Vanish 1 p) (a b : ℕ → P) :
    Match J (tower J p (fun i => ∑ j ∈ Finset.range (i+1), a j * b (i-j)))
      (tower J p a * tower J p b) := by
  have he : tower J p (fun i => ∑ j ∈ Finset.range (i+1), a j * b (i-j)) =
      ∑ i ∈ Finset.range (J+1), ∑ j ∈ Finset.range (J-i+1), (p^i*a i)*(p^j*b j) := by
    rw [← triangular J (fun i j => (p^i*a i)*(p^j*b j))]
    unfold tower
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have he : p^j * p^(i-j) = p^i := by
      rw [← pow_add,Nat.add_sub_of_le (by simpa using hj)]
    calc
      _ = (p^j*p^(i-j)) * (a j*b (i-j)) := by rw [he]
      _ = _ := by ring
  rw [he,tower,tower,Finset.sum_mul]
  refine match_sum _ _ _ ?_
  intro i hi
  rw [Finset.mul_sum]
  apply Match.symm
  refine match_tail (Nat.sub_le J i) ?_
  intro j hj _
  have hz := ((hp.power i).mul_right (a i)).mul ((hp.power j).mul_right (b j))
  exact hz.lower (by omega)

theorem tower_mul {J : ℕ} {p : P} {a b c : ℕ → P} (hp : Vanish 1 p)
    (h : ∀ i ≤ J, Match (J-i) (c i) (∑ j ∈ Finset.range (i+1), a j*b (i-j))) :
    Match J (tower J p c) (tower J p a * tower J p b) :=
  (tower_match hp h).trans (tower_mul_exact J hp a b)

theorem scalar_mul {J : ℕ} {p : P} {a b c : ℕ → ℂ} (hp : Vanish 1 p)
    (h : ∀ i ≤ J, c i = ∑ j ∈ Finset.range (i+1), a j*b (i-j)) :
    Match J (scalar J p c) (scalar J p a * scalar J p b) := by
  refine tower_mul hp ?_
  intro i hi
  apply Match.of_eq
  rw [h i hi,map_sum]
  simp only [map_mul]

theorem scalar_lower {J m : ℕ} {p : P} (hp : Vanish 1 p) (a : ℕ → ℂ) (hm : m ≤ J) :
    Match m (scalar J p a) (scalar m p a) := by
  unfold scalar tower
  refine match_tail hm ?_
  intro i hi _
  exact ((hp.power i).mul_right _).lower (by omega)

theorem scalar_congr {J : ℕ} (p : P) {a b : ℕ → ℂ} (h : ∀ i ≤ J, a i = b i) :
    scalar J p a = scalar J p b := by
  unfold scalar tower
  refine Finset.sum_congr rfl ?_
  intro i hi
  dsimp only
  rw [h i (by simpa using hi)]

theorem scalar_zero (J : ℕ) (p : P) : scalar J p (fun _ => 0) = 0 := by
  simp [scalar,tower]

theorem scalar_const (J : ℕ) (p : P) (w : ℂ) :
    scalar J p (fun i => if i = 0 then w else 0) = C w := by
  unfold scalar tower
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp
  · intro i _ hi
    simp [hi]

theorem scalar_add (J : ℕ) (p : P) (a b : ℕ → ℂ) :
    scalar J p (fun i => a i + b i) = scalar J p a + scalar J p b := by
  simp only [scalar,tower,map_add,mul_add,Finset.sum_add_distrib]

theorem scalar_sub (J : ℕ) (p : P) (a b : ℕ → ℂ) :
    scalar J p (fun i => a i - b i) = scalar J p a - scalar J p b := by
  simp only [scalar,tower,map_sub,mul_sub,Finset.sum_sub_distrib]

theorem scalar_sum {ι : Type*} (J : ℕ) (p : P) (s : Finset ι) (a : ι → ℕ → ℂ) :
    scalar J p (fun i => ∑ l ∈ s, a l i) = ∑ l ∈ s, scalar J p (a l) := by
  unfold scalar tower
  simp only [map_sum,Finset.mul_sum]
  exact Finset.sum_comm

theorem X_vanish : Vanish 1 (X : P) := by simpa using vanishing_x 1

theorem scalar_X (J : ℕ) (a : ℕ → ℂ) : scalar J X a = package J a := by
  unfold scalar tower package
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem coeff_scalar {J j : ℕ} {p : P} (hp : Vanish 1 p) (a : ℕ → ℂ) (hj : j ≤ J) :
    (scalar J p a).coeff j = ∑ i ∈ Finset.range (j+1), (p^i).coeff j * a i := by
  rw [scalar_lower hp a hj j le_rfl]
  unfold scalar tower
  rw [coeff_sum_fin]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [mul_comm,coeff_C_mul,mul_comm]

#print axioms triangular
#print axioms match_tail
#print axioms match_of_weight
#print axioms tower_match
#print axioms tower_mul_exact
#print axioms tower_mul
#print axioms scalar_mul
#print axioms scalar_lower
#print axioms scalar_congr
#print axioms scalar_zero
#print axioms scalar_const
#print axioms scalar_add
#print axioms scalar_sub
#print axioms scalar_sum
#print axioms X_vanish
#print axioms scalar_X
#print axioms coeff_scalar
end Helmholtz.Concentration.BTwo.Ge
end
