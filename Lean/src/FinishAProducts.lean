import FinishASymbol

/-! Ordinary binary symbolic calculus, used for individual pairs
at one fixed scale. The supports may vary without any lower bound
on their separation. All family estimates are derived below. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed

variable {Q : Quantizer} {A B : Collection} {h C D : ℝ} {X Y : Op} {S T : Set Pair}
    {n N J : ℕ}

/-- Chapter 4 of [Z]. The order and seminorms are fixed before
the input bound. Each formula applies at a single scale, after
transport by (x,ξ)=(sX,ξ). The output symbol is the finite Taylor
polynomial. Locality gives the indicated support. -/
structure Composition (Q : Quantizer) : Prop where
  linear : PolynomialRule Q
  cv : ∃ j : ℕ, ∃ c > (0:ℝ), ∀ h, InRange h → ∀ a S B, 0 ≤ B →
    Tested h j B S a → ‖Q h a‖ ≤ c*B
  dual : ∀ n N, ∃ j, ∀ B > (0:ℝ), ∃ C > (0:ℝ),
    ∀ h, InRange h → ∀ a S, IsClosed S → Tested h j B S a →
      Approx Q h n N C S (ContinuousLinearMap.adjoint (Q h a))
  binary : ∀ n N, ∃ j, ∀ B > (0:ℝ), ∃ C > (0:ℝ),
    ∀ h, InRange h → ∀ a b S T, IsClosed S → IsClosed T →
      Tested h j B S a → Tested h j B T b →
      Approx Q h n N C (S ∩ T) (Q h a * Q h b)

theorem control (r : InRange h) {Y : Op} (e : ‖X-Y‖ ≤ C*gap h^n)
    (hc : 0 ≤ C) (hy : ‖Y‖ ≤ D) : ‖X‖ ≤ C+D := by
  rw [← sub_add_cancel X Y]
  exact (norm_add_le _ _).trans (add_le_add
    (e.trans (mul_le_of_le_one_right hc (r.step n).2)) hy)

theorem expands (g : Composition Q) (p : Approximates Q A) : Expands Q A := by
  intro n N
  rcases n with _ | n
  · obtain ⟨j,c,hc,cv⟩ := g.cv
    obtain ⟨C,hC,he⟩ := p 0 j
    refine ⟨C+c*C,by positivity,?_⟩
    filter_upwards [eventually_range,he] with h r ht X S ha
    obtain ⟨hs,a,ha,hX⟩ := ht _ _ ha
    refine ⟨hs,fun _ => 0,fun i hi => (Nat.not_lt_zero i hi).elim,?_⟩
    simpa using control r hX hC.le (cv h r a S C hC.le ha)
  obtain ⟨C,hC,he⟩ := p (n+1) N
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_range,he] with h r ht X S ha
  obtain ⟨hs,a,ha,hX⟩ := ht _ _ ha
  let b : ℕ → Symbol := fun i => if i = 0 then a else 0
  refine ⟨hs,b,?_,?_⟩
  · intro j _
    have hj : Tested h N C S (b j) := by
      unfold b
      split
      · exact ha
      exact tested_zero h N S hC.le
    exact ⟨hj.smooth,hj.support,hj.jets⟩
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simpa only [b,if_true,pow_zero,one_smul] using hX
  intro i _ hi
  rw [show b i = 0 from if_neg hi,g.linear.zero r.1,smul_zero]

theorem Composition.adjoint (g : Composition Q) (p : Expands Q A) :
    Expands Q (Dual A) := by
  apply expands g
  intro n N
  obtain ⟨j,hj⟩ := g.dual n N
  obtain ⟨C,hC,ha⟩ := approximate g.linear p n j
  obtain ⟨D,hD,hq⟩ := hj C hC
  refine ⟨D+C,by positivity,?_⟩
  filter_upwards [eventually_range,ha] with h r he X S hx
  obtain ⟨Y,hy,rfl⟩ := hx
  obtain ⟨hs,a,hb,hu⟩ := he Y S hy
  apply (hq h r a S hs hb).change r _ hC.le
  rw [← map_sub,ContinuousLinearMap.adjoint.norm_map]
  exact hu

theorem perturb {P R : Op} {u v : ℝ}
    (hx : ‖X-P‖ ≤ C*u) (hy : ‖Y-R‖ ≤ D*u)
    (hp : ‖P‖ ≤ v) (hr : ‖Y‖ ≤ D+v) (hc : 0 ≤ C) (hd : 0 ≤ D) (hu : 0 ≤ u) :
    ‖X*Y-P*R‖ ≤ (C*(D+v)+v*D)*u := by
  rw [show X*Y-P*R = (X-P)*Y+P*(Y-R) by rw [sub_mul,mul_sub,sub_add_sub_cancel]]
  refine (norm_add_le _ _).trans ?_
  have hv := (norm_nonneg _).trans hp
  calc
    _ ≤ C*u*(D+v)+v*(D*u) := add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul hx hr (norm_nonneg _) (mul_nonneg hc hu)))
      ((norm_mul_le _ _).trans (mul_le_mul hp hy (norm_nonneg _) hv))
    _ = _ := by ring

theorem Composition.product (g : Composition Q) (p : Expands Q A) (q : Expands Q B) :
    Expands Q (Compose A B) := by
  apply expands g
  intro n N
  obtain ⟨j,hj⟩ := g.binary n N
  obtain ⟨k,c,hc,cv⟩ := g.cv
  obtain ⟨C,hC,ha⟩ := approximate g.linear p n (max j k)
  obtain ⟨D,hD,hb⟩ := approximate g.linear q n (max j k)
  let M := max C D
  have hM : 0 < M := hC.trans_le (le_max_left _ _)
  obtain ⟨H,hH,he⟩ := hj M hM
  refine ⟨H+(C*(D+c*M)+c*M*D),by positivity,?_⟩
  filter_upwards [eventually_range,ha,hb] with h r h₁ h₂ W U hw
  obtain ⟨X,Y,S,T,hx,hy,rfl,rfl⟩ := hw
  obtain ⟨hs,a,ha,hx'⟩ := h₁ X S hx
  obtain ⟨ht,b,hb,hy'⟩ := h₂ Y T hy
  have hp := cv h r a S M hM.le (ha.weaken (le_max_right _ _) (le_max_left _ _))
  have hq := cv h r b T M hM.le (hb.weaken (le_max_right _ _) (le_max_right _ _))
  have he' := he h r a b S T hs ht
    (ha.weaken (le_max_left _ _) (le_max_left _ _))
    (hb.weaken (le_max_left _ _) (le_max_right _ _))
  exact he'.change r (perturb hx' hy' hp (control r hy' hD.le hq)
    hC.le hD.le (r.step _).1) (by positivity)

end Helmholtz.StaticConstruction.Standard.Fixed
end
