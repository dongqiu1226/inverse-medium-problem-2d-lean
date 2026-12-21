import HourBStationary

/-! Lemma 5.6, lower end of the frequency range. The hypothesis is
kρ ≥ 1. If k < 1 the estimate at frequency one bounds the sum of
the two endpoint contributions. This avoids assuming k ≥ 1 in the
statement on the short arcs. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform.Arc
open Helmholtz.Paper.Stationary
open Helmholtz.Simple.FiniteMorse.RealArc
open Helmholtz.Simple.PhaseLift (edgeMeasure wave_norm)
open MeasureTheory Set Filter Metric
open scoped Real
set_option maxHeartbeats 3000000

variable {k ρ R C T L : ℝ} {F : Optics} {q : PairX}
  {a : ℝ → ℝ} {b : ℝ → ℂ}

theorem freq_pos (hρ : 0 < ρ) (hl : 1 ≤ k*ρ) : 0 < k :=
  pos_of_mul_pos_left (zero_lt_one.trans_le hl) hρ.le

theorem remainder_floor (hρ : 0 < ρ) (hl : 1 ≤ k*ρ) :
    1/(k*(k*ρ)) ≤ scaleLoss k ρ := by
  have hprod := zero_lt_one.trans_le hl
  have hs : 0 < ρ*Real.sqrt (k*ρ) := by positivity
  have hg := (quart_pos hprod).trans_le (loss_bounds hl hs).2.1
  rw [← budget_scale,budget]
  exact le_add_of_nonneg_left (by positivity)

theorem remainder_pos (hρ : 0 < ρ) (hl : 1 ≤ k*ρ) : 0 < scaleLoss k ρ :=
  lt_of_lt_of_le (by have := freq_pos hρ hl; positivity) (remainder_floor hρ hl)

theorem unit_bound (hρ : 1 ≤ ρ) : scaleLoss 1 ρ ≤ 3 := by
  have hp := zero_lt_one.trans_le hρ
  have hs : 0 < ρ*Real.sqrt ρ := by positivity
  rw [← budget_scale,budget,one_mul,one_mul]
  have hu := (loss_bounds hρ hs).2.2.2
  have hd : loss ρ (ρ*Real.sqrt ρ) / ρ^2 ≤ 2 :=
    (div_le_iff₀ (by positivity : 0 < ρ^2)).mpr (by nlinarith)
  have he : 1/ρ ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using hρ)
  linarith

theorem absorb (hρ : 0 < ρ) (hr : ρ ≤ R) (hl : 1 ≤ k*ρ) (hk : k ≤ 1) :
    1 ≤ R*scaleLoss k ρ := by
  have hp := freq_pos hρ hl
  have hu := hρ.trans_le hr
  have hz := zero_lt_one.trans_le hl
  calc
    1 ≤ R*(1/(k*(k*ρ))) := by
      rw [← mul_div_assoc,mul_one,le_div_iff₀ (mul_pos hp hz),one_mul]
      exact (mul_le_of_le_one_left hz.le hk).trans
        ((mul_le_of_le_one_left hρ.le hk).trans hr)
    _ ≤ _ := mul_le_mul_of_nonneg_left (remainder_floor hρ hl) hu.le

def crude (R L T : ℝ) := (edgeMeasure L).real univ * (T+R*T)

theorem integral_bound (hT : 0 < T) (hk : 0 < k) (hr : k⁻¹ ≤ R)
    (ha : Controlled 3 T a) (hb : Controlled 1 T b) (φ : ℝ → ℝ) :
    ‖oscillatory (edgeMeasure L) φ k a b‖ ≤ crude R L T := by
  letI := observation_edge_finite L
  have he : (∫ _t, T+R*T ∂edgeMeasure L) = crude R L T := by
    rw [integral_const,smul_eq_mul] <;> rfl
  rw [oscillatory,← he]
  apply norm_integral_le_of_norm_le (integrable_const _)
  filter_upwards with x
  rw [norm_mul,wave_norm,one_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_inv,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hk.le]
  exact add_le_add (ha.value x)
    (mul_le_mul hr (hb.value x) (norm_nonneg _) ((inv_pos.mpr hk).le.trans hr))

def smallCost (R L T C : ℝ) :=
  (crude R L T ^ 2 + R*(crude R L T ^ 2 + C*3))*R

theorem small_nn (hr : 0 < R) (hc : 0 < C) : 0 ≤ smallCost R L T C := by
  unfold smallCost
  positivity

theorem low (hT : 0 < T) (hc : 0 < C) (hρ : 0 < gapRadius q)
    (hR : gapRadius q ≤ R) (hl : 1 ≤ k*gapRadius q) (hk : k ≤ 1)
    (ha : Controlled 3 T a) (hb : Controlled 1 T b)
    (hu : |‖oscillatory (edgeMeasure L) (F.phase q) 1 a b‖^2 -
      ∑ e : Bool, F.contribution 1 q a e| ≤ C*scaleLoss 1 (gapRadius q)) :
    |‖oscillatory (edgeMeasure L) (F.phase q) k a b‖^2 -
      ∑ e : Bool, F.contribution k q a e| ≤ smallCost R L T C*scaleLoss k (gapRadius q) := by
  have hp := freq_pos hρ hl
  have hj : 1 ≤ gapRadius q := hl.trans (mul_le_of_le_one_left hρ.le hk)
  have hm := hj.trans hR
  have hR' := hρ.trans_le hR
  have hi : k⁻¹ ≤ R := by
    rw [← one_div,div_le_iff₀ hp,mul_comm]
    exact hl.trans (mul_le_mul_of_nonneg_left hR hp.le)
  let U := crude R L T
  have h₁ (w : ℝ) (hw : 0 < w) (hi' : w⁻¹ ≤ R) :
      ‖oscillatory (edgeMeasure L) (F.phase q) w a b‖^2 ≤ U^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (integral_bound hT hw hi' ha hb _) _
  have hx : |∑ e : Bool, F.contribution 1 q a e| ≤ U^2+C*3 := by
    have ht := h₁ 1 one_pos (by simpa using hm)
    have hq := (abs_le.mp hu)
    have hz := mul_le_mul_of_nonneg_left (unit_bound hj) hc.le
    exact abs_le.mpr ⟨by linarith [sq_nonneg U,sq_nonneg ‖oscillatory (edgeMeasure L) (F.phase q) 1 a b‖],by linarith⟩
  have he : ∑ e : Bool, F.contribution k q a e =
      k⁻¹ * ∑ e : Bool, F.contribution 1 q a e := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    unfold Optics.contribution
    rw [one_mul,div_eq_mul_inv (2*π) (k*gapRadius q),mul_inv,div_eq_mul_inv (2*π) (gapRadius q)]
    ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_pos (inv_pos.mpr hp)]
  have hq := add_le_add (h₁ k hp hi) (mul_le_mul hi hx (abs_nonneg _) hR'.le)
  apply hq.trans
  change _ ≤ ((U^2+R*(U^2+C*3))*R)*_
  rw [mul_assoc]
  exact le_mul_of_one_le_right (by positivity) (absorb hρ hR hl hk)

#print axioms low
end Helmholtz.Simple.Upper.Uniform.Arc
end
