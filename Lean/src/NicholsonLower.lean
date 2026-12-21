import NicholsonOrder

/-!
Lemmas 2.3 and 5.1. A lower bound for the outgoing multiplier
uniform in the angular order. All constants are selected before
the order and the frequency. The only special-function input is
the same positive-kernel identity as in the upper bounds.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology
namespace Helmholtz.Radial

def lowerRate (x₀ : ℝ) := (8/π^2)*min 1 x₀*Real.exp (-(min 1 x₀)*Real.sinh 2)

theorem lowerRate_pos {x₀ : ℝ} (hx₀ : 0 < x₀) : 0 < lowerRate x₀ := by
  have ha := lt_min zero_lt_one hx₀
  unfold lowerRate
  positivity

theorem sinh_tangent {t : ℝ} (ht : 0 ≤ t) : 0 ≤ t*Real.cosh t - Real.sinh t := by
  let F := fun s : ℝ => s*Real.cosh s - Real.sinh s
  have hd (s : ℝ) : HasDerivAt F (s*Real.sinh s) s := by
    convert ((hasDerivAt_id' s).mul (Real.hasDerivAt_cosh s)).sub
      (Real.hasDerivAt_sinh s) using 1 <;> first | rfl | (simp [F] <;> ring)
  have hf : MonotoneOn F (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun s _ => (hd s).continuousAt.continuousWithinAt
    · exact fun s _ => (hd s).differentiableAt.differentiableWithinAt
    · intro s hs
      have hp := (interior_subset hs).1
      rw [(hd s).deriv]
      exact mul_nonneg hp (Real.sinh_nonneg_iff.mpr hp)
  simpa only [F,zero_mul,Real.sinh_zero,sub_zero] using
    hf (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

theorem sinh_chord {t : ℝ} (ht : 0 < t) (h₁ : t ≤ 1) :
    Real.sinh t ≤ t*Real.sinh 1 := by
  let F := fun s : ℝ => Real.sinh s / s
  have hd (s : ℝ) (hs : s ∈ Icc t 1) :
      HasDerivAt F ((s*Real.cosh s-Real.sinh s)/s^2) s := by
    have hp := ht.trans_le hs.1
    convert (Real.hasDerivAt_sinh s).div (hasDerivAt_id' s) hp.ne' using 1
      <;> first | rfl | simp [F,mul_comm]
  have hf : MonotoneOn F (Icc t 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have h := interior_subset hs
      rw [(hd s h).deriv]
      exact div_nonneg (sinh_tangent (ht.le.trans h.1)) (sq_nonneg _)
  have h := hf (left_mem_Icc.mpr h₁) (right_mem_Icc.mpr h₁) h₁
  unfold F at h
  rw [div_one,div_le_iff₀ ht] at h
  exact h.trans_eq (mul_comm _ _)

def innerBox (r : ℝ) : Set (ℝ × ℝ) := Ioo 0 r ×ˢ Ioo 0 1

theorem innerBox_lower {a x : ℝ} (ha : 0 < a) (hx : a ≤ x)
    (j : ℕ) {q : ℝ × ℝ} (hq : q ∈ innerBox (a/x)) :
    Real.exp (-a*Real.sinh 2) ≤ weight j x q := by
  have hp := ha.trans_le hx
  have ht : 0 < q.1 := hq.1.1
  have hu : 0 < q.2 := hq.2.1
  have ht' : q.1 ≤ 1 := hq.1.2.le.trans ((div_le_iff₀ hp).mpr (by simpa using hx))
  have ht'' : q.1*x ≤ a := (le_div_iff₀ hp).mp hq.1.2.le
  have hc : Real.cosh q.2 ≤ Real.cosh 1 := Real.cosh_le_cosh.mpr
    (by rw [abs_of_pos hu,abs_one]; exact hq.2.2.le)
  have he : Real.sinh 2 = 2*Real.sinh 1*Real.cosh 1 := by
    calc
      _ = Real.sinh (1+1) := by norm_num
      _ = _ := by rw [Real.sinh_add]; ring
  have hs : 0 ≤ Real.sinh 1 := Real.sinh_nonneg_iff.mpr zero_le_one
  have hb : 2*x*Real.sinh q.1*Real.cosh q.2 ≤ a*Real.sinh 2 := by
    calc
      _ ≤ 2*x*(q.1*Real.sinh 1)*Real.cosh 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (sinh_chord ht ht') (by positivity))
          hc (Real.cosh_pos _).le (by positivity)
      _ = (q.1*x)*(2*Real.sinh 1*Real.cosh 1) := by ring
      _ ≤ a*(2*Real.sinh 1*Real.cosh 1) :=
        mul_le_mul_of_nonneg_right ht'' (mul_nonneg (by positivity) (Real.cosh_pos _).le)
      _ = _ := by rw [he]
  unfold weight
  refine le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_cosh _))
  rw [Real.exp_le_exp,neg_mul]
  exact neg_le_neg hb

theorem innerBox_integral {r : ℝ} (hr : 0 < r) (c : ℝ) :
    (∫ _q in innerBox r, c) = r*c := by
  have hv : volume (innerBox r) = ENNReal.ofReal r := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)) (Ioo 0 r ×ˢ Ioo 0 1) = _
    rw [Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo]
    simp
  rw [setIntegral_const]
  change (volume (innerBox r)).toReal • c = _
  rw [hv,ENNReal.toReal_ofReal hr.le,smul_eq_mul]

theorem quadrant_lower {j : ℕ} {a x : ℝ} (ha : 0 < a) (hx : a ≤ x)
    (hi : IntegrableOn (weight j x) quadrant) :
    a/x * Real.exp (-a*Real.sinh 2) ≤ ∫ q in quadrant, weight j x q := by
  let c := Real.exp (-a*Real.sinh 2)
  let r := a/x
  have hr : 0 < r := div_pos ha (ha.trans_le hx)
  have hm : MeasurableSet (innerBox r) := measurableSet_Ioo.prod measurableSet_Ioo
  have hs : innerBox r ⊆ quadrant := fun q hq => ⟨hq.1.1,hq.2.1⟩
  have hc : IntegrableOn (fun _ : ℝ × ℝ => c) (innerBox r) := by
    have hk : IsCompact (Icc (0:ℝ) r ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have hv : Continuous (fun _ : ℝ × ℝ => c) := continuous_const
    exact (hv.continuousOn.integrableOn_compact hk).mono_set
      (fun _ hq => ⟨⟨hq.1.1.le,hq.1.2.le⟩,⟨hq.2.1.le,hq.2.2.le⟩⟩)
  have ht : Integrable ((innerBox r).indicator (fun _ => c)) (volume.restrict quadrant) := by
    rw [integrable_indicator_iff hm,IntegrableOn,Measure.restrict_restrict hm,inter_eq_left.mpr hs]
    exact hc
  have he : (∫ q in quadrant, (innerBox r).indicator (fun _ => c) q) ≤
      ∫ q in quadrant, weight j x q := by
    apply integral_mono ht hi
    intro q
    by_cases h : q ∈ innerBox r
    · rw [indicator_of_mem h]
      exact innerBox_lower ha hx j h
    · rw [indicator_of_notMem h]
      exact mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
  rw [integral_indicator hm,Measure.restrict_restrict hm,inter_eq_left.mpr hs,
    innerBox_integral hr] at he
  exact he

theorem lower_rate {H : Profile} (h : Nicholson H) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (j : ℕ) {x : ℝ} (hx : x₀ ≤ x) : lowerRate x₀ ≤ x*‖H j x‖^2 := by
  have hp := hx₀.trans_le hx
  let a := min 1 x₀
  have ha : 0 < a := lt_min zero_lt_one hx₀
  obtain ⟨hi,he⟩ := h j x hp
  have hb := quadrant_lower ha ((min_le_right 1 x₀).trans hx) hi
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 8/π^2)) hp.le)
  apply le_of_eq
  change 8/π^2*a*Real.exp (-a*Real.sinh 2) = x*(8/π^2*(a/x*Real.exp (-a*Real.sinh 2)))
  field_simp
  <;> ring

theorem lower_all {H : Profile} (h : Nicholson H) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, ∀ x : ℝ, x₀ ≤ x → c ≤ x*‖H j x‖^2 :=
  ⟨lowerRate x₀,lowerRate_pos hx₀,fun j _ hx => lower_rate h hx₀ j hx⟩

#print axioms lowerRate_pos
#print axioms sinh_tangent
#print axioms sinh_chord
#print axioms innerBox_lower
#print axioms innerBox_integral
#print axioms quadrant_lower
#print axioms lower_rate
#print axioms lower_all

end Helmholtz.Radial
end
