import AngularRepresentative

/-!
# Uniform low angular approximation by two Taylor polynomials

Class C, Lemma 5.8. Expand the two opposite angular characters
separately, retaining powers below ceil(N/2) in *each* factor. Their
difference of exponents has magnitude strictly below N/2. A geometric
weight on the exponential tail avoids using Stirling's approximation.
-/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace Helmholtz.Optimality.AngularParity

def truncation (N : ℕ) := (N+1)/2

def term (z : ℂ) (l : ℕ) : ℂ := z^l / (l.factorial:ℂ)
def taylor (z : ℂ) (L : ℕ) := ∑ l ∈ Finset.range L, term z l

theorem exp_series (z : ℂ) : HasSum (term z) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

theorem positive_series (r : ℝ) :
    HasSum (fun l : ℕ => r^l / (l.factorial:ℝ)) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp r

theorem term_norm (z : ℂ) (l : ℕ) : ‖term z l‖ = ‖z‖^l / (l.factorial:ℝ) := by
  rw [term,norm_div,norm_pow,← Complex.ofReal_natCast,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

theorem taylor_bound (z : ℂ) (L : ℕ) : ‖taylor z L‖ ≤ Real.exp ‖z‖ := by
  have h := positive_series ‖z‖
  refine (norm_sum_le _ _).trans ?_
  simp only [term_norm]
  exact (h.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq h.tsum_eq

theorem remainder_weight (z : ℂ) (L : ℕ) :
    ‖Complex.exp z - taylor z L‖ ≤ Real.exp (4*‖z‖) / 4^L := by
  have he := exp_series z
  have hg := positive_series (4*‖z‖)
  have final (K : ℕ) (hK : L ≤ K) :
      ‖taylor z K - taylor z L‖ ≤ Real.exp (4*‖z‖) / 4^L := by
    let S := Finset.range K \ Finset.range L
    have hs : taylor z K - taylor z L = ∑ n ∈ S, term z n :=
      (Finset.sum_sdiff_eq_sub (Finset.range_mono hK)).symm
    rw [hs,le_div_iff₀ (by positivity)]
    calc
      _ ≤ (∑ n ∈ S, ‖term z n‖) * 4^L :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
      _ = ∑ n ∈ S, ‖term z n‖ * 4^L := Finset.sum_mul _ _ _
      _ ≤ ∑ n ∈ S, (4*‖z‖)^n / (n.factorial:ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' : L ≤ n := le_of_not_gt fun hl => (Finset.mem_sdiff.mp hn).2 (Finset.mem_range.mpr hl)
        rw [term_norm,mul_pow]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hn')
          (by positivity : 0 ≤ ‖z‖^n/(n.factorial:ℝ))).trans_eq (by ring)
      _ ≤ _ := (hg.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq hg.tsum_eq
  have hl : Filter.Tendsto (fun K => ‖taylor z K - taylor z L‖) Filter.atTop
      (nhds ‖Complex.exp z - taylor z L‖) :=
    (he.tendsto_sum_nat.sub_const _).norm
  exact le_of_tendsto hl ((Filter.eventually_ge_atTop L).mono (fun K hK => final K hK))

def positiveArg (k : ℝ) (p : ℂ) (t : ℝ) :=
  ((k:ℂ)*Complex.I/2) * (p * turn t)
def negativeArg (k : ℝ) (p : ℂ) (t : ℝ) :=
  ((k:ℂ)*Complex.I/2) * conj (p * turn t)

theorem wave_split (k : ℝ) (p : ℂ) (t : ℝ) :
    turn (k*ray p t) = Complex.exp (positiveArg k p t) * Complex.exp (negativeArg k p t) := by
  unfold turn
  rw [← Complex.exp_add]
  congr 1
  change (((k*ray p t:ℝ):ℂ)*Complex.I) = _
  unfold positiveArg negativeArg ray
  rw [Complex.ofReal_mul,Complex.re_eq_add_conj]
  ring

theorem argument_size {k : ℝ} (hk : 0 ≤ k) (p : ℂ) (t : ℝ) :
    ‖positiveArg k p t‖ = k/2*‖p‖ ∧ ‖negativeArg k p t‖ = k/2*‖p‖ := by
  simp only [positiveArg,negativeArg,Complex.norm_conj,norm_mul,norm_div,Complex.norm_real,
    Complex.norm_ofNat,Real.norm_of_nonneg hk,Complex.norm_I,turn_unit,mul_one,and_self]

theorem double_remainder {z w : ℂ} (hw : ‖z‖ = ‖w‖) (L : ℕ) :
    ‖Complex.exp z * Complex.exp w - taylor z L * taylor w L‖ ≤
        2*Real.exp (5*‖z‖) / 4^L := by
  have hexp : ‖Complex.exp w‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [show Complex.exp z * Complex.exp w - taylor z L * taylor w L =
      (Complex.exp z - taylor z L)*Complex.exp w +
        taylor z L*(Complex.exp w - taylor w L) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add
    (mul_le_mul (remainder_weight z L) hexp (norm_nonneg _) (by positivity))
    (mul_le_mul (taylor_bound z L) (remainder_weight w L) (norm_nonneg _)
      (Real.exp_pos _).le)).trans_eq ?_
  rw [← hw,show 5*‖z‖ = 4*‖z‖+‖z‖ by ring,Real.exp_add]
  ring

def finiteTail (N : ℕ) : ℝ := 2 * (Real.exp 1 / 4)^(truncation N)

theorem finite_ratio : 0 < Real.exp 1 / 4 ∧ Real.exp 1 / 4 < 1 :=
  ⟨by positivity,by linarith [Real.exp_one_lt_d9]⟩

theorem uniform_truncation {N : ℕ} {k : ℝ}
    (hk : 0 ≤ k) (hK : k ≤ 2*N/Real.exp 1) {p : ℂ} (hp : ‖p‖ ≤ 1/4) (t : ℝ) :
    ‖turn (k*ray p t) -
      taylor (positiveArg k p t) (truncation N) * taylor (negativeArg k p t) (truncation N)‖ ≤
        finiteTail N := by
  have htr : (N:ℝ) ≤ 2*(truncation N : ℝ) := by
    exact_mod_cast (show N ≤ 2*truncation N by unfold truncation; omega)
  have hz : 5*(k/2 * ‖p‖) ≤ truncation N := by
    calc
      _ ≤ 5*((2*N/Real.exp 1)/2 * (1/4)) := by gcongr
      _ = 5*N/(4*Real.exp 1) := by ring
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity)]
        have he : 10 ≤ 4*Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) (truncation N))]
  obtain ⟨ha,hb⟩ := argument_size hk p t
  rw [wave_split]
  refine (double_remainder (ha.trans hb.symm) (truncation N)).trans ?_
  rw [ha,finiteTail,div_pow,← Real.exp_nat_mul,mul_one,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) (by norm_num)) (by positivity)

/-- A low vector is any finite sum of eigenvectors with index strictly
less than N/2 in absolute value. -/
inductive Low {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (U : Operator V) (N : ℕ) : V → Prop
  | zero : Low U N 0
  | eigen (i : ℤ) (v : V) : 2*i.natAbs < N → U v = rootPhase N i • v → Low U N v
  | add {x y : V} : Low U N x → Low U N y → Low U N (x+y)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {U T : Operator V} {N : ℕ}

theorem low_sum (S : Finset ℕ) (u : ℕ → V)
    (hu : ∀ i ∈ S, Low U N (u i)) : Low U N (∑ i ∈ S, u i) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Low.zero
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact Low.add (hu _ (Finset.mem_insert_self _ _))
      (ih (fun i hi => hu i (Finset.mem_insert_of_mem hi)))

theorem low_pair (hN : 0 < N)
    (hU : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y)
    (hT : ∀ x, U (T x) = -T (U x)) {v w : V} (hv : Low U N v) (hw : Low U N w) :
    inner ℂ v (T w) = 0 := by
  induction hv with
  | zero => exact inner_zero_left _
  | add _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
  | eigen i v hi hu =>
    induction hw with
    | zero => rw [map_zero,inner_zero_right]
    | add _ _ hx hy => rw [map_add,inner_add_right,hx,hy,add_zero]
    | eigen j w hj ht =>
      have he := hU v (T w)
      rw [hu,hT,ht,map_smul,inner_smul_left,inner_neg_right,inner_smul_right] at he
      by_contra hn
      have ho : rootPhase N i = -rootPhase N j := by
        apply mul_right_cancel₀ hn
        calc
          _ = rootPhase N i * (conj (rootPhase N i) *
              -(rootPhase N j * inner ℂ v (T w))) := congrArg _ he.symm
          _ = _ := by rw [← mul_assoc,phase_cancel,one_mul]; ring
      rcases high_index hN ho with h|h <;> omega

/-- Pointwise control requires no angular Parseval. -/
theorem signal_estimate (hN : 0 < N)
    (hU : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y)
    (hT : ∀ x, U (T x) = -T (U x))
    {A B δ : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ δ)
    (hbound : ∀ y, ‖T y‖ ≤ A*‖y‖)
    {x y v w : V} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (hv : Low U N v) (hw : Low U N w)
    (h₁ : ‖x-v‖ ≤ δ * B) (h₂ : ‖y-w‖ ≤ δ * B) :
    ‖inner ℂ x (T y)‖ ≤ A * B^2 * δ * (2+δ) := by
  have hzero := low_pair hN hU hT hv hw
  have he : inner ℂ x (T y) =
      inner ℂ (x-v) (T y) + inner ℂ v (T (y-w)) := by
    rw [map_sub,inner_sub_left,inner_sub_right,hzero]
    ring
  have h₃ : ‖v‖ ≤ B + δ*B := by linarith [norm_sub_norm_le v x,norm_sub_rev x v]
  rw [he]
  refine (norm_add_le _ _).trans ?_
  exact (add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul h₁
      ((hbound _).trans (mul_le_mul_of_nonneg_left hy ha)) (norm_nonneg _) (by positivity)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul h₃
      ((hbound _).trans (mul_le_mul_of_nonneg_left h₂ ha)) (norm_nonneg _) (by positivity)))).trans_eq
    (by ring)

#print axioms exp_series
#print axioms positive_series
#print axioms term_norm
#print axioms taylor_bound
#print axioms remainder_weight
#print axioms wave_split
#print axioms argument_size
#print axioms double_remainder
#print axioms finite_ratio
#print axioms uniform_truncation
#print axioms low_sum
#print axioms low_pair
#print axioms signal_estimate

end Helmholtz.Optimality.AngularParity
end
