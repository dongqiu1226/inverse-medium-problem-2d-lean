import GeMixed

/-!
Appendix B.2, lines 2968–2972. Classification C.
Lift a simple zero in the angular variable. The correction is not
assumed real. The same construction will be used at the initial point
of a ray, with transverse momentum as target.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

theorem same_power_high {n m : ℕ} {p q : P}
    (hp : Vanish 1 p) (hq : Vanish 1 q) (he : Match n p q) (hm : m ≠ 1) :
    Match (n+1) (p^m) (q^m) := by
  cases m with
  | zero => simp only [pow_zero]; exact Match.refl _ _
  | succ m =>
    have h₁ : 1 ≤ m := by omega
    have h₂ := (vanishes_iff.mp (he.pow m)).mul hp
    have h₃ := (vanishes_iff.mp he).mul ((hq.power m).lower h₁)
    apply vanishes_iff.mpr
    rw [show p^(m+1)-q^(m+1) = (p^m-q^m)*p + (p-q)*q^m by ring]
    exact h₂.add h₃

theorem mixed_linear {J n : ℕ} {p q : P} (hn : n+1 ≤ J) (hp : Vanish 1 p)
    (hq : Vanish 1 q) (he : Match n p q) (a : Table) :
    (mixed J p a).coeff (n+1) - (mixed J q a).coeff (n+1) =
      (p.coeff (n+1)-q.coeff (n+1)) * a 0 1 := by
  rw [mixed_coeff hp a hn,mixed_coeff hq a hn,← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp only [Nat.sub_zero]
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
    · rw [pow_one,pow_one,sub_mul]
    · intro m _ hm
      rw [same_power_high hp hq he hm _ le_rfl,sub_self]
  · intro i _ hi
    refine sub_eq_zero.mpr (Finset.sum_congr rfl ?_)
    intro m _
    rw [he.pow m (n+1-i) (by omega)]

theorem angle_step {J n : ℕ} {a : Table} {p v : P} (hn : n+1 ≤ J)
    (ha : a 0 1 ≠ 0) (hp : Vanish 1 p) (he : Match n (mixed J p a) v) :
    ∃ q : P, Vanish 1 q ∧ Match (n+1) (mixed J q a) v := by
  let c := (v.coeff (n+1)-(mixed J p a).coeff (n+1)) / a 0 1
  let q := p + C c * X^(n+1)
  have h₀ := (vanishing_x (n+1)).mul_left (C c)
  have hq : Vanish 1 q := hp.add (h₀.lower (by omega))
  have hqp : Match n q p := by
    intro i hi
    unfold q
    rw [coeff_add,h₀ i (by omega),add_zero]
  have hq₁ : q.coeff (n+1) - p.coeff (n+1) = c := by
    simp [q,coeff_C_mul]
  refine ⟨q,hq,?_⟩
  intro i hi
  rcases eq_or_lt_of_le hi with h|h
  · subst i
    have ht := mixed_linear hn hq hp hqp a
    rw [hq₁,show c*a 0 1 = v.coeff (n+1)-(mixed J p a).coeff (n+1)
      from div_mul_cancel₀ _ ha] at ht
    linear_combination ht
  · have hi' : i ≤ n := by omega
    have hsame : Match n (mixed J q a) (mixed J p a) := by
      unfold mixed tower
      refine match_sum _ _ _ ?_
      intro j _
      refine (Match.refl _ _).mul ?_
      unfold scalar tower
      refine match_sum _ _ _ ?_
      intro k _
      exact (hqp.pow k).mul (Match.refl _ _)
    exact (hsame i hi').trans (he i hi')

theorem lift_angle (J : ℕ) (a : Table) (v : P) (h₀ : a 0 0 = v.coeff 0)
    (h₁ : a 0 1 ≠ 0) :
    ∃ p : P, Vanish 1 p ∧ Match J (mixed J p a) v := by
  suffices h : ∀ n ≤ J, ∃ p : P, Vanish 1 p ∧ Match n (mixed J p a) v from h J le_rfl
  intro n hn
  induction n with
  | zero =>
    have hp : Vanish 1 (0:P) := fun i _ => by simp
    refine ⟨0,hp,?_⟩
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi,mixed_base _ hp,h₀]
  | succ n ih =>
    obtain ⟨p,hp,he⟩ := ih (by omega)
    exact angle_step hn h₁ hp he

theorem choose_correction (J : ℕ) (a : Table) (v : P) (h₀ : a 0 0 = v.coeff 0)
    (h₁ : a 0 1 ≠ 0) :
    ∃ f : ℕ → ℂ, Match J (mixed J (correction J f) a) v := by
  obtain ⟨p,hp,he⟩ := lift_angle J a v h₀ h₁
  exact ⟨fun n => p.coeff n,(mixed_equal (correction_match J hp) a).trans he⟩

#print axioms same_power_high
#print axioms mixed_linear
#print axioms angle_step
#print axioms lift_angle
#print axioms choose_correction
end Helmholtz.Concentration.BTwo.Ge
end
