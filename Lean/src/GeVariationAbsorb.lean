import GeTravelSize

/-!
Appendix B.2, lines 2990–3000. Classification C.
The variation envelope closes inductively. Every positive order of
the position and velocity has a normalized derivative at most h.
The weaker but sufficient factor h is retained to the end.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

variable {N J n : ℕ} {μ : MetricJet} {x p v : Trajectory} {g : Multiplier}
  {z z' : Plane} {C A h t s : ℝ}

def earlier (x v : Trajectory) (s h : ℝ) (N : ℕ) :=
  ∀ j : ℕ, 0 < j → j < N → held x v s j h

theorem weighted_change (ha : 1 ≤ A) (hh : h ∈ Ioo 0 1)
    (he : earlier x v s h N) (hN : held x v s N (h*A)) (ht : t ∈ seg)
    (l : Fin 2) (hn₀ : 0 < n) (hn : n ≤ N) :
    |changeAt x s n t l| ≤ h*2 * weight N A n ∧
    |changeAt v s n t l| ≤ 2 * weight N A n := by
  have h₁ := hh.1
  have h₂ := hh.2
  rcases eq_or_lt_of_le hn with rfl|h
  · rw [weight,if_neg (lt_irrefl _)]
    obtain ⟨ha₀,ha₁⟩ := hN l t ht
    constructor <;> nlinarith
  · rw [weight,if_pos h]
    obtain ⟨ha₀,ha₁⟩ := he n hn₀ h l t ht
    constructor <;> linarith

theorem motion_variations (hx : RayC (J+2) x) (hv : RayC (J+2) v)
    (ha : 1 ≤ A) (hh : h ∈ Ioo 0 1) (hn : N ≤ J+1)
    (hs : s ∈ Window) (ht : t ∈ seg) (hf : ∀ l, |v t s l| ≤ 2)
    (he : earlier x v s h N) (hN : held x v s N (h*A)) :
    MovingAt N A s 2 h (x t) ∧ componentCap N A s 2 (v t) := by
  constructor
  · refine ⟨(hx.parameter ht hs).mono (by omega),by norm_num,?_⟩
    intro l j hj₀ hj
    exact (weighted_change ha hh he hN ht l hj₀ hj).1
  · intro l
    refine ⟨((hv.parameter ht hs).column l).mono (by omega),by norm_num,?_⟩
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl|hj₀
    · rw [rc_zero]
      exact (hf l).trans (le_mul_of_one_le_right (by norm_num) (weight_one ha _ _))
    · exact (weighted_change ha hh he hN ht l hj₀ hj).2

theorem absorb_order (hr : RayFamily (J+2) (scaledMetric μ J h) z z' x p g)
    (hm : MetricSmooth J μ) (hb : smallRows J (scaledMetric μ J h) C h)
    (hf : NearFlat (1/2) (scaledMetric μ J h))
    (hz : z ∈ K) (hz' : z' ∈ K) (hne : z ≠ z') (hs : s ∈ Window)
    (hC : 0 ≤ C) (hh : h ∈ Ioo 0 1) (hn₀ : 0 < N) (hn : N ≤ J+1)
    (hK : variationCost N 2 C * h < 1)
    (he : earlier x (velocityRay p g) s h N) :
    held x (velocityRay p g) s N h := by
  have hc := scaled_window hm h
  have hv := hr.2.1.velocity hr.2.2.1
  apply ceiling_absorb hr.1 hv (by omega) hs hh.1 hK
  intro A ha hN l
  apply variation_control hr hc hf hn₀ hn hs
  intro t ht
  obtain ⟨hx,hv'⟩ := motion_variations hr.1 hv ha hh hn hs (inside ht)
    (bounded_speed hr hm hf hz hz' hne (inside ht) hs) he hN
  have hu := K_sub_U (hr.2.2.2.2.1 t (inside ht) s hs).1
  exact variation_bound hc hb hf hx hv' hu hs hC hh ha hn hn₀ l

theorem all_orders (hr : RayFamily (J+2) (scaledMetric μ J h) z z' x p g)
    (hm : MetricSmooth J μ) (hb : smallRows J (scaledMetric μ J h) C h)
    (hf : NearFlat (1/2) (scaledMetric μ J h))
    (hz : z ∈ K) (hz' : z' ∈ K) (hne : z ≠ z') (hs : s ∈ Window)
    (hC : 0 ≤ C) (hh : h ∈ Ioo 0 1)
    (hK : ∀ j ≤ J+1, variationCost j 2 C * h < 1) :
    ∀ j : ℕ, 0 < j → j ≤ J+1 → held x (velocityRay p g) s j h := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj₀ hj
    apply absorb_order hr hm hb hf hz hz' hne hs hC hh hj₀ hj (hK _ hj)
    exact fun i hi hi' ↦ ih i hi' hi (by omega)

#print axioms weighted_change
#print axioms motion_variations
#print axioms absorb_order
#print axioms all_orders
end Helmholtz.Concentration.BTwo.Ge
end
